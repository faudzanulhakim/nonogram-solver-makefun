// Nonogram solver: bitset line solving, contradiction probing, DFS search.
// Deterministic: budgets count work units (line solves), never the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNK = 0, FILLED = 1, EMPTY = 2;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

let WORK = 0;
let WORK_LIMIT = Infinity;

// Line automaton as a tape of states: gap, block-0 filled states, gap, ...
// Transitions are a few BigInt ops per cell.
function buildTape(clues) {
  let gapMask = 0n, fillMask = 0n, endMask = 0n, s = 0;
  gapMask |= 1n << BigInt(s); s++;
  for (let b = 0; b < clues.length; b++) {
    for (let r = 0; r < clues[b]; r++) {
      fillMask |= 1n << BigInt(s);
      if (r === clues[b] - 1) endMask |= 1n << BigInt(s);
      s++;
    }
    gapMask |= 1n << BigInt(s); s++;
  }
  const acceptMask = (1n << BigInt(s - 1)) | (clues.length ? 1n << BigInt(s - 2) : 0n);
  return { gapMask, fillMask, endMask, acceptMask };
}
const tapeCache = new Map();
function tapeFor(clues) {
  const key = clues.join(',');
  let t = tapeCache.get(key);
  if (!t) { t = buildTape(clues); tapeCache.set(key, t); }
  return t;
}

// Returns forced assignments [pos, val, ...] or null on contradiction.
function solveLine(line, clues) {
  WORK++;
  const n = line.length, T = tapeFor(clues);
  const F = new Array(n + 1), B = new Array(n + 1);
  F[0] = 1n;
  for (let pos = 0; pos < n; pos++) {
    const v = line[pos], f = F[pos];
    let nx = 0n;
    if (v !== FILLED) nx |= (f & T.gapMask) | ((f & T.endMask) << 1n);
    if (v !== EMPTY) nx |= (f << 1n) & T.fillMask;
    F[pos + 1] = nx;
    if (nx === 0n) return null;
  }
  if ((F[n] & T.acceptMask) === 0n) return null;
  B[n] = T.acceptMask;
  for (let pos = n - 1; pos >= 0; pos--) {
    const v = line[pos], b = B[pos + 1];
    let pv = 0n;
    if (v !== FILLED) pv |= (b & T.gapMask) | ((b >> 1n) & T.endMask);
    if (v !== EMPTY) pv |= (b & T.fillMask) >> 1n;
    B[pos] = pv;
  }
  const forced = [];
  for (let pos = 0; pos < n; pos++) {
    if (line[pos] !== UNK) continue;
    const canFill = (((F[pos] << 1n) & T.fillMask) & B[pos + 1]) !== 0n;
    const canEmpty = (((F[pos] & T.gapMask) | ((F[pos] & T.endMask) << 1n)) & B[pos + 1]) !== 0n;
    if (canFill && !canEmpty) forced.push(pos, FILLED);
    else if (canEmpty && !canFill) forced.push(pos, EMPTY);
    else if (!canFill && !canEmpty) return null;
  }
  return forced;
}

function getLine(P, grid, isRow, idx) {
  const { W, H } = P;
  const line = new Array(isRow ? W : H);
  if (isRow) { const base = idx * W; for (let i = 0; i < W; i++) line[i] = grid[base + i]; }
  else for (let i = 0; i < H; i++) line[i] = grid[i * W + idx];
  return line;
}

function propagate(P, grid, dR0, dC0) {
  const { W, H, rowClues, colClues } = P;
  const dR = dR0 ? dR0.slice() : new Uint8Array(H).fill(1);
  const dC = dC0 ? dC0.slice() : new Uint8Array(W).fill(1);
  let progress = true;
  while (progress) {
    progress = false;
    for (let y = 0; y < H; y++) {
      if (!dR[y]) continue;
      dR[y] = 0;
      if (WORK > WORK_LIMIT) return 'stuck';
      const f = solveLine(getLine(P, grid, true, y), rowClues[y]);
      if (f === null) return 'contradiction';
      const base = y * W;
      for (let j = 0; j < f.length; j += 2) {
        const idx = base + f[j];
        if (grid[idx] === UNK) { grid[idx] = f[j + 1]; dC[f[j]] = 1; progress = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!dC[x]) continue;
      dC[x] = 0;
      if (WORK > WORK_LIMIT) return 'stuck';
      const f = solveLine(getLine(P, grid, false, x), colClues[x]);
      if (f === null) return 'contradiction';
      for (let j = 0; j < f.length; j += 2) {
        const idx = f[j] * W + x;
        if (grid[idx] === UNK) { grid[idx] = f[j + 1]; dR[f[j]] = 1; progress = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) return 'stuck';
  return 'solved';
}

function countUnk(grid) {
  let c = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) c++;
  return c;
}

// Try every unknown cell both ways; a contradiction forces the other value.
function probeRound(P, grid) {
  const { W, H } = P;
  let deduced = true;
  while (deduced) {
    deduced = false;
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== UNK) continue;
      if (WORK > WORK_LIMIT) return 'stuck';
      const x = idx % W, y = (idx / W) | 0;
      for (const val of [FILLED, EMPTY]) {
        const trial = grid.slice();
        trial[idx] = val;
        const dR = new Uint8Array(H); dR[y] = 1;
        const dC = new Uint8Array(W); dC[x] = 1;
        const st = propagate(P, trial, dR, dC);
        if (st === 'contradiction') {
          grid[idx] = val === FILLED ? EMPTY : FILLED;
          const dR2 = new Uint8Array(H); dR2[y] = 1;
          const dC2 = new Uint8Array(W); dC2[x] = 1;
          const st2 = propagate(P, grid, dR2, dC2);
          if (st2 === 'contradiction') return 'contradiction';
          if (st2 === 'solved') return 'solved';
          deduced = true;
          break;
        }
        if (st === 'solved') { grid.set(trial); return 'solved'; }
      }
    }
  }
  return countUnk(grid) === 0 ? 'solved' : 'stuck';
}

function search(P, grid) {
  if (WORK > WORK_LIMIT) return null;
  let st = propagate(P, grid);
  if (st === 'contradiction') return null;
  if (st === 'solved') return grid;
  if (countUnk(grid) <= 400) {
    st = probeRound(P, grid);
    if (st === 'contradiction') return null;
    if (st === 'solved') return grid;
  }
  const { W, H } = P;
  const rowUnk = new Int32Array(H), colUnk = new Int32Array(W);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === UNK) { rowUnk[y]++; colUnk[x]++; }
  let best = -1, bestScore = Infinity;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const idx = y * W + x;
    if (grid[idx] !== UNK) continue;
    const s = rowUnk[y] + colUnk[x];
    if (s < bestScore) { bestScore = s; best = idx; }
  }
  if (best < 0) return grid;
  for (const val of [FILLED, EMPTY]) {
    const trial = grid.slice();
    trial[best] = val;
    const r = search(P, trial);
    if (r) return r;
    if (WORK > WORK_LIMIT) return null;
  }
  return null;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const pc = (s) => {
    const t = (s ?? '').trim();
    if (!t || t === '0') return [];
    return t.split(/\s+/).map(Number).filter((n) => n > 0);
  };
  const rowClues = [], colClues = [];
  for (let y = 0; y < H; y++) rowClues.push(pc(lines[1 + y]));
  for (let x = 0; x < W; x++) colClues.push(pc(lines[1 + H + x]));
  return { W, H, rowClues, colClues };
}

function budgetFor(P) {
  const area = P.W * P.H;
  if (area <= 700) return 60000;
  if (area <= 1200) return 100000;
  if (area <= 2600) return 220000;
  return 130000;
}

for (const id of readdirSync(I).sort()) {
  const P = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  WORK_LIMIT = WORK + budgetFor(P);
  const grid = new Int8Array(P.W * P.H);
  let st = propagate(P, grid);
  let result = grid;
  if (st === 'stuck') {
    st = probeRound(P, grid);
    if (st === 'stuck') {
      const r = search(P, grid.slice());
      if (r) result = r;
    }
  }
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let row = '';
    for (let x = 0; x < P.W; x++) row += result[y * P.W + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
