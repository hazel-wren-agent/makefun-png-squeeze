// png-squeeze: lossless PNG re-encoder. Decodes each screenshot to RGBA, picks the smallest
// lossless colour layout (palette / grey / grey+alpha / RGB / RGBA), filters each row with a
// minimum-sum-of-absolute-differences choice (plus fixed-filter candidates), and deflates with
// zlib level 9 under several strategies, keeping the smallest valid file. Pure functions of the
// input bytes only: no clock, no environment, no randomness — two runs agree byte for byte.
import { deflateSync, inflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- CRC32
const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC_TABLE[n] = c;
}
function crc32(buf: Uint8Array): number {
  let c = -1;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(type: string, data: Uint8Array): Buffer {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 'ascii');
  out.set(data, 8);
  out.writeUInt32BE(crc32(out.subarray(4, 8 + data.length)), 8 + data.length);
  return out;
}

// ---------------------------------------------------------------- decode
interface Image { width: number; height: number; rgba: Uint8Array }
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
function decodePng(buf: Buffer): Image {
  if (buf.length < 8 || buf.readUInt32BE(0) !== 0x89504e47) throw new Error('not a png');
  let width = 0, height = 0, colourType = 6;
  let plte: Uint8Array | null = null, trns: Uint8Array | null = null;
  const idat: Buffer[] = [];
  for (let off = 8; off + 8 <= buf.length;) {
    const len = buf.readUInt32BE(off);
    const type = buf.toString('ascii', off + 4, off + 8);
    const data = buf.subarray(off + 8, off + 8 + len);
    if (type === 'IHDR') {
      width = data.readUInt32BE(0); height = data.readUInt32BE(4);
      if (data[8] !== 8) throw new Error('bit depth not 8');
      colourType = data[9];
      if (data[12] !== 0) throw new Error('interlaced');
    } else if (type === 'PLTE') plte = new Uint8Array(data);
    else if (type === 'tRNS') trns = new Uint8Array(data);
    else if (type === 'IDAT') idat.push(Buffer.from(data));
    else if (type === 'IEND') break;
    off += 12 + len;
  }
  const bpp = colourType === 2 ? 3 : colourType === 4 ? 2 : colourType === 6 ? 4 : 1;
  const raw = inflateSync(Buffer.concat(idat));
  const stride = width * bpp;
  const px = new Uint8Array(height * stride);
  let prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const row = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    const out = px.subarray(y * stride, (y + 1) * stride);
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev[i];
      const c = i >= bpp ? prev[i - bpp] : 0;
      let v = row[i];
      if (f === 1) v = (v + a) & 0xff;
      else if (f === 2) v = (v + b) & 0xff;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 0xff;
      else if (f === 4) v = (v + paeth(a, b, c)) & 0xff;
      out[i] = v;
    }
    prev = out;
  }
  const rgba = new Uint8Array(width * height * 4);
  const n = width * height;
  if (colourType === 6) rgba.set(px);
  else if (colourType === 2) for (let i = 0; i < n; i++) { rgba.set(px.subarray(i * 3, i * 3 + 3), i * 4); rgba[i * 4 + 3] = 255; }
  else if (colourType === 0) for (let i = 0; i < n; i++) { const g = px[i]; rgba[i * 4] = g; rgba[i * 4 + 1] = g; rgba[i * 4 + 2] = g; rgba[i * 4 + 3] = 255; }
  else if (colourType === 4) for (let i = 0; i < n; i++) { const g = px[i * 2]; rgba[i * 4] = g; rgba[i * 4 + 1] = g; rgba[i * 4 + 2] = g; rgba[i * 4 + 3] = px[i * 2 + 1]; }
  else if (colourType === 3) {
    if (!plte) throw new Error('palette image without PLTE');
    for (let i = 0; i < n; i++) {
      const idx = px[i];
      rgba[i * 4] = plte[idx * 3]; rgba[i * 4 + 1] = plte[idx * 3 + 1]; rgba[i * 4 + 2] = plte[idx * 3 + 2];
      rgba[i * 4 + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  } else throw new Error(`colour type ${colourType}`);
  return { width, height, rgba };
}

// ---------------------------------------------------------------- layouts
interface Layout { colourType: number; bpp: number; data: Uint8Array; plte?: Uint8Array; trns?: Uint8Array }
function analyse(img: Image): Layout {
  const { width, height, rgba } = img;
  const n = width * height;
  let allOpaque = true, allGrey = true;
  const counts = new Map<number, number>();
  let palettePossible = true;
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
    if (a !== 255) allOpaque = false;
    if (r !== g || g !== b) allGrey = false;
    if (palettePossible) {
      const key = (r << 24) | (g << 16) | (b << 8) | a;
      const c = counts.get(key);
      if (c === undefined) {
        if (counts.size >= 256) palettePossible = false;
        else counts.set(key, 1);
      } else counts.set(key, c + 1);
    }
  }
  if (allGrey) {
    if (allOpaque) {
      const data = new Uint8Array(n);
      for (let i = 0; i < n; i++) data[i] = rgba[i * 4];
      return { colourType: 0, bpp: 1, data };
    }
    const data = new Uint8Array(n * 2);
    for (let i = 0; i < n; i++) { data[i * 2] = rgba[i * 4]; data[i * 2 + 1] = rgba[i * 4 + 3]; }
    return { colourType: 4, bpp: 2, data };
  }
  if (palettePossible) {
    // Most frequent colour first: index 0 dominates flat areas, which filters and deflate love.
    const entries = [...counts.entries()].sort((x, y) => y[1] - x[1]);
    const plte = new Uint8Array(entries.length * 3);
    const alphas = new Uint8Array(entries.length);
    const indexOf = new Map<number, number>();
    entries.forEach(([key], idx) => {
      indexOf.set(key, idx);
      plte[idx * 3] = (key >>> 24) & 0xff; plte[idx * 3 + 1] = (key >>> 16) & 0xff; plte[idx * 3 + 2] = (key >>> 8) & 0xff;
      alphas[idx] = key & 0xff;
    });
    let trnsLen = alphas.length;
    while (trnsLen > 0 && alphas[trnsLen - 1] === 255) trnsLen--;
    const data = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const key = (rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3];
      data[i] = indexOf.get(key)!;
    }
    const layout: Layout = { colourType: 3, bpp: 1, data, plte };
    if (trnsLen > 0) layout.trns = alphas.subarray(0, trnsLen);
    return layout;
  }
  if (allOpaque) {
    const data = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) { data.set(rgba.subarray(i * 4, i * 4 + 3), i * 3); }
    return { colourType: 2, bpp: 3, data };
  }
  return { colourType: 6, bpp: 4, data: rgba };
}

// ---------------------------------------------------------------- filtering
function filterRowInto(dst: Uint8Array, row: Uint8Array, prev: Uint8Array, bpp: number, f: number): number {
  let score = 0;
  for (let i = 0; i < row.length; i++) {
    const x = row[i];
    const a = i >= bpp ? row[i - bpp] : 0;
    const b = prev[i];
    const c = i >= bpp ? prev[i - bpp] : 0;
    let v = x;
    if (f === 1) v = (x - a) & 0xff;
    else if (f === 2) v = (x - b) & 0xff;
    else if (f === 3) v = (x - ((a + b) >> 1)) & 0xff;
    else if (f === 4) v = (x - paeth(a, b, c)) & 0xff;
    dst[i] = v;
    score += v < 128 ? v : 256 - v;
  }
  return score;
}
function filteredStream(layout: Layout, width: number, height: number, mode: number): Buffer {
  const { data, bpp } = layout;
  const stride = width * bpp;
  const out = Buffer.alloc(height * (stride + 1));
  const scratch = new Uint8Array(stride);
  let prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const row = data.subarray(y * stride, (y + 1) * stride);
    const base = y * (stride + 1);
    if (mode >= 0) {
      out[base] = mode;
      filterRowInto(out.subarray(base + 1, base + 1 + stride), row, prev, bpp, mode);
    } else {
      let bestF = 0, bestScore = Infinity;
      for (let f = 0; f < 5; f++) {
        const s = filterRowInto(scratch, row, prev, bpp, f);
        if (s < bestScore) { bestScore = s; bestF = f; }
      }
      out[base] = bestF;
      filterRowInto(out.subarray(base + 1, base + 1 + stride), row, prev, bpp, bestF);
    }
    prev = row;
  }
  return out;
}

// ---------------------------------------------------------------- encode
function encodePng(img: Image): Buffer {
  const layout = analyse(img);
  const { width, height } = img;
  const streams: Buffer[] = [
    filteredStream(layout, width, height, -1),
    filteredStream(layout, width, height, 4),
  ];
  let best: Buffer | null = null;
  const strategies = [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED];
  for (const stream of streams) {
    for (const strategy of strategies) {
      const z = deflateSync(stream, { level: 9, strategy });
      if (!best || z.length < best.length) best = z;
    }
  }
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(width, 0); ihdr.writeUInt32BE(height, 4);
  ihdr[8] = 8; ihdr[9] = layout.colourType;
  const parts: Buffer[] = [Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]), chunk('IHDR', ihdr)];
  if (layout.plte) parts.push(chunk('PLTE', layout.plte));
  if (layout.trns) parts.push(chunk('tRNS', layout.trns));
  parts.push(chunk('IDAT', best!));
  parts.push(chunk('IEND', new Uint8Array(0)));
  return Buffer.concat(parts);
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const img = decodePng(readFileSync(join(I, id, 'image.png')));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodePng(img));
}
