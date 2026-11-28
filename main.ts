// png-squeeze: lossless PNG re-encoder. Decodes each screenshot to RGBA, screens several lossless
// forms — palette in two orderings, grey / grey+alpha, RGB, RGBA, and tRNS-keyed forms that drop
// the alpha channel when every transparent pixel shares one colour — filters each form's rows by
// per-row heuristics (minimum signed sum, fewest distinct byte pairs) and fixed filters, deflates
// every candidate with zlib level 9 and keeps the smallest valid file. Pure functions of the input
// bytes only: no clock, no environment, no randomness — two runs agree byte for byte.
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
  else if (colourType === 2) {
    const key = trns && trns.length >= 6 ? (trns.readUInt16BE(0) << 16) | (trns.readUInt16BE(2) << 8) | trns.readUInt16BE(4) : -1;
    for (let i = 0; i < n; i++) {
      rgba.set(px.subarray(i * 3, i * 3 + 3), i * 4);
      rgba[i * 4 + 3] = key >= 0 && ((px[i * 3] << 16) | (px[i * 3 + 1] << 8) | px[i * 3 + 2]) === key ? 0 : 255;
    }
  }
  else if (colourType === 0) {
    const key = trns && trns.length >= 2 ? trns.readUInt16BE(0) : -1;
    for (let i = 0; i < n; i++) { const g = px[i]; rgba[i * 4] = g; rgba[i * 4 + 1] = g; rgba[i * 4 + 2] = g; rgba[i * 4 + 3] = g === key ? 0 : 255; }
  }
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

// ---------------------------------------------------------------- forms
interface Form { colourType: number; bpp: number; data: Uint8Array; plte?: Uint8Array; trns?: Uint8Array }
interface Analysis {
  opaque: boolean; grey: boolean;
  colours: Map<number, number> | null; // RGBA key -> count, null when more than 256
  key: number; // the single RGB shared by every alpha-0 pixel, or -1
}
function analyse(rgba: Uint8Array): Analysis {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map<number, number>();
  let many = false;
  let key = -1, keyBad = false;
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
    if (a !== 255) {
      opaque = false;
      if (a !== 0) keyBad = true;
      else {
        const v = (r << 16) | (g << 8) | b;
        if (key === -1) key = v;
        else if (key !== v) keyBad = true;
      }
    }
    if (r !== g || g !== b) grey = false;
    if (!many) {
      const k = (r << 24) | (g << 16) | (b << 8) | a;
      const c = counts.get(k);
      if (c === undefined) {
        if (counts.size >= 256) many = true;
        else counts.set(k, 1);
      } else counts.set(k, c + 1);
    }
  }
  if (!keyBad && key >= 0) {
    for (let i = 0; i < n; i++) {
      if (rgba[i * 4 + 3] === 255 && ((rgba[i * 4] << 16) | (rgba[i * 4 + 1] << 8) | rgba[i * 4 + 2]) === key) { keyBad = true; break; }
    }
  }
  return { opaque, grey, colours: many ? null : counts, key: keyBad ? -1 : key };
}
function paletteForm(rgba: Uint8Array, colours: Map<number, number>, order: 'count' | 'luminance'): Form {
  const lum = (k: number) => 299 * ((k >>> 24) & 0xff) + 587 * ((k >>> 16) & 0xff) + 114 * ((k >>> 8) & 0xff);
  const entries = [...colours.entries()].sort((x, y) => {
    const ax = x[0] & 0xff, ay = y[0] & 0xff;
    const tx = ax === 255 ? 1 : 0, ty = ay === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && ax !== ay) return ax - ay;
    if (order === 'luminance') return lum(x[0]) - lum(y[0]) || x[0] - y[0];
    return y[1] - x[1] || x[0] - y[0];
  });
  const plte = new Uint8Array(entries.length * 3);
  const alphas = new Uint8Array(entries.length);
  const indexOf = new Map<number, number>();
  entries.forEach(([k], idx) => {
    indexOf.set(k, idx);
    plte[idx * 3] = (k >>> 24) & 0xff; plte[idx * 3 + 1] = (k >>> 16) & 0xff; plte[idx * 3 + 2] = (k >>> 8) & 0xff;
    alphas[idx] = k & 0xff;
  });
  let trnsLen = alphas.length;
  while (trnsLen > 0 && alphas[trnsLen - 1] === 255) trnsLen--;
  const n = rgba.length >>> 2;
  const data = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    const k = (rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3];
    data[i] = indexOf.get(k)!;
  }
  const form: Form = { colourType: 3, bpp: 1, data, plte };
  if (trnsLen > 0) form.trns = alphas.subarray(0, trnsLen);
  return form;
}
function channelForm(rgba: Uint8Array, an: Analysis): Form {
  const n = rgba.length >>> 2;
  if (an.grey) {
    if (an.opaque || an.key >= 0) {
      const data = new Uint8Array(n);
      for (let i = 0; i < n; i++) data[i] = rgba[i * 4];
      const form: Form = { colourType: 0, bpp: 1, data };
      if (an.key >= 0) { const t = new Uint8Array(2); t[1] = (an.key >>> 16) & 0xff; form.trns = t; }
      return form;
    }
    const data = new Uint8Array(n * 2);
    for (let i = 0; i < n; i++) { data[i * 2] = rgba[i * 4]; data[i * 2 + 1] = rgba[i * 4 + 3]; }
    return { colourType: 4, bpp: 2, data };
  }
  if (an.opaque || an.key >= 0) {
    const data = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) data.set(rgba.subarray(i * 4, i * 4 + 3), i * 3);
    const form: Form = { colourType: 2, bpp: 3, data };
    if (an.key >= 0) {
      const t = new Uint8Array(6);
      t[1] = (an.key >>> 16) & 0xff; t[3] = (an.key >>> 8) & 0xff; t[5] = an.key & 0xff;
      form.trns = t;
    }
    return form;
  }
  return { colourType: 6, bpp: 4, data: rgba };
}
function formsOf(img: Image): Form[] {
  const an = analyse(img.rgba);
  const forms: Form[] = [];
  if (an.colours !== null) {
    forms.push(paletteForm(img.rgba, an.colours, 'count'));
    forms.push(paletteForm(img.rgba, an.colours, 'luminance'));
    if (!an.grey) return forms;
  }
  forms.push(channelForm(img.rgba, an));
  return forms;
}

// ---------------------------------------------------------------- filtering
function filterRow(dst: Uint8Array, row: Uint8Array, prev: Uint8Array, bpp: number, f: number): void {
  for (let i = 0; i < row.length; i++) {
    const x = row[i];
    const a = i >= bpp ? row[i - bpp] : 0;
    const b = prev[i];
    const c = i >= bpp ? prev[i - bpp] : 0;
    if (f === 0) dst[i] = x;
    else if (f === 1) dst[i] = (x - a) & 0xff;
    else if (f === 2) dst[i] = (x - b) & 0xff;
    else if (f === 3) dst[i] = (x - ((a + b) >> 1)) & 0xff;
    else dst[i] = (x - paeth(a, b, c)) & 0xff;
  }
}
type Choice = number | 'msad' | 'pairs';
function filteredStream(form: Form, width: number, height: number, choice: Choice): Buffer {
  const { data, bpp } = form;
  const stride = width * bpp;
  const out = Buffer.alloc(height * (stride + 1));
  const scratch = new Uint8Array(stride);
  const seen = new Uint32Array(65536);
  let stamp = 0;
  let prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const row = data.subarray(y * stride, (y + 1) * stride);
    const base = y * (stride + 1);
    if (typeof choice === 'number') {
      out[base] = choice;
      filterRow(out.subarray(base + 1, base + 1 + stride), row, prev, bpp, choice);
    } else {
      let bestF = 0, best = Infinity;
      for (let f = 0; f < 5; f++) {
        filterRow(scratch, row, prev, bpp, f);
        let cost = 0;
        if (choice === 'msad') {
          for (let i = 0; i < stride; i++) { const v = scratch[i]; cost += v < 128 ? v : 256 - v; }
        } else {
          stamp++;
          for (let i = 1; i < stride; i++) {
            const p = (scratch[i - 1] << 8) | scratch[i];
            if (seen[p] !== stamp) { seen[p] = stamp; cost++; }
          }
        }
        if (cost < best) { best = cost; bestF = f; }
      }
      out[base] = bestF;
      filterRow(out.subarray(base + 1, base + 1 + stride), row, prev, bpp, bestF);
    }
    prev = row;
  }
  return out;
}

// ---------------------------------------------------------------- encode
function encodePng(img: Image): Buffer {
  const { width, height } = img;
  let bestForm: Form | null = null;
  let bestZ: Buffer | null = null;
  let bestStream: Buffer | null = null;
  let bestTotal = Infinity;
  for (const form of formsOf(img)) {
    const choices: Choice[] = form.colourType === 3 ? [0, 'msad', 'pairs'] : ['msad', 'pairs', 0, 4];
    const overhead = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    for (const choice of choices) {
      const stream = filteredStream(form, width, height, choice);
      const z = deflateSync(stream, { level: 9 });
      const total = z.length + overhead;
      if (total < bestTotal) { bestTotal = total; bestForm = form; bestZ = z; bestStream = stream; }
    }
  }
  const zAlt = deflateSync(bestStream!, { level: 9, strategy: constants.Z_FILTERED });
  if (zAlt.length < bestZ!.length) bestZ = zAlt;
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(width, 0); ihdr.writeUInt32BE(height, 4);
  ihdr[8] = 8; ihdr[9] = bestForm!.colourType;
  const parts: Buffer[] = [Buffer.from([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]), chunk('IHDR', ihdr)];
  if (bestForm!.plte) parts.push(chunk('PLTE', bestForm!.plte));
  if (bestForm!.trns) parts.push(chunk('tRNS', bestForm!.trns));
  parts.push(chunk('IDAT', bestZ!));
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
