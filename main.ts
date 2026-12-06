// Rubik's cube solver: near-optimal search in the half-turn metric.
// Engine: IDA*/branch-and-bound over the whole cube with an admissible heuristic that is the max of
//   - a symmetry-reduced corner pattern database (corner permutation class x twist, exact corner distance),
//   - twist x UD-slice and flip x UD-slice distance tables, looked up along all three axes,
// and a Kociemba two-phase search for a quick first answer. Every table is built at start-up and every
// search is bounded by node counts, never by the clock, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- cubie level (Kociemba's conventions; corner orientation 3..5 marks a mirrored cube) ----------
type Cc = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const id = (): Cc => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) });
function mul(a: Cc, b: Cc): Cc {
  const r = id();
  for (let i = 0; i < 8; i++) {
    const x = a.co[b.cp[i]], y = b.co[i];
    let o;
    if (x < 3) o = y < 3 ? (x + y) % 3 : x + y >= 6 ? x + y - 3 : x + y;
    else o = y < 3 ? (x - y < 3 ? x - y + 3 : x - y) : x - y < 0 ? x - y + 3 : x - y;
    r.cp[i] = a.cp[b.cp[i]];
    r.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    r.ep[i] = a.ep[b.ep[i]];
    r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) & 1;
  }
  return r;
}
function inv(a: Cc): Cc {
  const r = id();
  for (let i = 0; i < 12; i++) r.ep[a.ep[i]] = i;
  for (let i = 0; i < 12; i++) r.eo[i] = a.eo[r.ep[i]];
  for (let i = 0; i < 8; i++) r.cp[a.cp[i]] = i;
  for (let i = 0; i < 8; i++) {
    const o = a.co[r.cp[i]];
    r.co[i] = o >= 3 ? o : (3 - o) % 3;
  }
  return r;
}
const same = (a: Cc, b: Cc) => a.cp.every((v, i) => v === b.cp[i] && a.co[i] === b.co[i]) && a.ep.every((v, i) => v === b.ep[i] && a.eo[i] === b.eo[i]);
const mk = (cp: number[], co: number[], ep: number[], eo: number[]): Cc => ({ cp, co, ep, eo });

// The six face turns U R F D L B (corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR).
const BASIC = [
  mk([3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]),
  mk([0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]),
];
const MV: Cc[] = [];
for (let f = 0; f < 6; f++) {
  let c = BASIC[f];
  for (let p = 0; p < 3; p++) {
    MV.push(c);
    c = mul(c, BASIC[f]);
  }
}
const NAME = (m: number) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3];
const INVM = (m: number) => m - (m % 3) + 2 - (m % 3);

// Symmetries: 48 cubes, index 16*urf3 + 8*f2 + 2*u4 + lr2; the first 16 keep the UD axis.
const SYM: Cc[] = [];
{
  const URF3 = mk([0, 4, 5, 1, 3, 7, 6, 2], [1, 2, 1, 2, 2, 1, 2, 1], [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1]);
  const F2 = mk([5, 4, 7, 6, 1, 0, 3, 2], [0, 0, 0, 0, 0, 0, 0, 0], [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], Array(12).fill(0));
  const U4 = mk([3, 0, 1, 2, 7, 4, 5, 6], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]);
  const LR2 = mk([1, 0, 3, 2, 5, 4, 7, 6], [3, 3, 3, 3, 3, 3, 3, 3], [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10], Array(12).fill(0));
  let c = id();
  for (let a = 0; a < 3; a++) {
    for (let b = 0; b < 2; b++) {
      for (let d = 0; d < 4; d++) {
        for (let e = 0; e < 2; e++) {
          SYM.push(c);
          c = mul(c, LR2);
        }
        c = mul(c, U4);
      }
      c = mul(c, F2);
    }
    c = mul(c, URF3);
  }
}
const SYMINV = SYM.map((s) => SYM.findIndex((t) => same(mul(s, t), id())));
const conj = (x: Cc, s: number) => mul(mul(SYM[s], x), SYM[SYMINV[s]]);
// Frames: the cube seen along each of the three axes (conjugated by URF3^k); FM[k][m] is move m seen in frame k.
const FRAME = [0, 16, 32];
const FM = FRAME.map((s) => MV.map((mv) => MV.findIndex((t) => same(t, conj(mv, s)))));

// ---------- coordinates ----------
const fact = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permIdx(p: number[], off: number, n: number, base: number) {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let k = 0;
    for (let j = i + 1; j < n; j++) if (p[off + j] < p[off + i]) k++;
    r = r * (n - i) + k;
  }
  return r;
}
function permSet(r: number, n: number, base: number) {
  const k = new Array(n);
  for (let i = n - 1; i >= 0; i--) {
    k[i] = r % (n - i);
    r = (r / (n - i)) | 0;
  }
  const left = Array.from({ length: n }, (_, i) => i + base);
  return k.map((v) => left.splice(v, 1)[0]);
}
const Cnk = (n: number, k: number) => {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return Math.round(r);
};
const getTwist = (c: Cc) => c.co.slice(0, 7).reduce((t, v) => t * 3 + v, 0);
const getFlip = (c: Cc) => c.eo.slice(0, 11).reduce((t, v) => t * 2 + v, 0);
function getSlice(c: Cc) {
  let a = 0, x = 0;
  for (let j = 11; j >= 0; j--) if (c.ep[j] >= 8) a += Cnk(11 - j, ++x);
  return a;
}
function setTwist(t: number) {
  const c = id();
  let s = 0;
  for (let i = 6; i >= 0; i--) {
    c.co[i] = t % 3;
    s += c.co[i];
    t = (t / 3) | 0;
  }
  c.co[7] = (3 - (s % 3)) % 3;
  return c;
}
function setFlip(f: number) {
  const c = id();
  let s = 0;
  for (let i = 10; i >= 0; i--) {
    c.eo[i] = f & 1;
    s += f & 1;
    f >>= 1;
  }
  c.eo[11] = s & 1;
  return c;
}
function setSlice(a: number) {
  const c = id();
  c.ep.fill(-1);
  let x = 4;
  for (let j = 0; j < 12; j++) {
    if (a - Cnk(11 - j, x) >= 0) {
      c.ep[j] = 8 + 4 - x;
      a -= Cnk(11 - j, x--);
    }
  }
  for (let j = 0, k = 0; j < 12; j++) if (c.ep[j] < 0) c.ep[j] = k++;
  return c;
}
const getCP = (c: Cc) => permIdx(c.cp, 0, 8, 0);
const setCP = (r: number) => ({ ...id(), cp: permSet(r, 8, 0) });
const getUE = (c: Cc) => permIdx(c.ep, 0, 8, 0);
const getSP = (c: Cc) => permIdx(c.ep, 8, 4, 8);

function moveTable(n: number, set: (v: number) => Cc, get: (c: Cc) => number, moves: number[], part: 'c' | 'e') {
  const t = new Uint16Array(n * moves.length);
  for (let v = 0; v < n; v++) {
    const c = set(v);
    for (let k = 0; k < moves.length; k++) t[v * moves.length + k] = get(mul(c, MV[moves[k]]));
  }
  return t;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const N_TW = 2187, N_FL = 2048, N_SL = 495, N_CP = 40320, N_UE = 40320, N_SP = 24;

const twMv = moveTable(N_TW, setTwist, getTwist, ALL, 'c');
const flMv = moveTable(N_FL, setFlip, getFlip, ALL, 'e');
const slMv = moveTable(N_SL, setSlice, getSlice, ALL, 'e');
// Permutation move tables straight from the permutations: (x * m)[i] = x[m[i]].
function permTable(moves: number[][]) {
  const t = new Uint16Array(N_CP * moves.length), q = new Array(8);
  for (let v = 0; v < N_CP; v++) {
    const p = permSet(v, 8, 0);
    for (let k = 0; k < moves.length; k++) {
      for (let i = 0; i < 8; i++) q[i] = p[moves[k][i]];
      t[v * moves.length + k] = permIdx(q, 0, 8, 0);
    }
  }
  return t;
}
const cpMv = permTable(MV.map((m) => m.cp));
const cpMv2 = new Uint16Array(N_CP * 10);
for (let v = 0; v < N_CP; v++) for (let k = 0; k < 10; k++) cpMv2[v * 10 + k] = cpMv[v * 18 + P2[k]];
const ueMv2 = permTable(P2.map((m) => MV[m].ep.slice(0, 8)));
const spMv2 = moveTable(N_SP, (r) => ({ ...id(), ep: [0, 1, 2, 3, 4, 5, 6, 7, ...permSet(r, 4, 8)] }), getSP, P2, 'e');

// Distance table over the product of two coordinates (index a*nb+b), by breadth-first search.
function bfs2(na: number, nb: number, A: Uint16Array, B: Uint16Array, nm: number) {
  const N = na * nb, T = new Uint8Array(N).fill(255);
  T[0] = 0;
  let filled = 1;
  for (let d = 0; filled < N; d++) {
    for (let i = 0; i < N; i++) {
      if (T[i] !== d) continue;
      const a = (i / nb) | 0, b = i - a * nb;
      for (let m = 0; m < nm; m++) {
        const j = A[a * nm + m] * nb + B[b * nm + m];
        if (T[j] === 255) {
          T[j] = d + 1;
          filled++;
        }
      }
    }
  }
  return T;
}
const twSl = bfs2(N_TW, N_SL, twMv, slMv, 18), flSl = bfs2(N_FL, N_SL, flMv, slMv, 18);
const cpSp = bfs2(N_CP, N_SP, cpMv2, spMv2, 10);
const ueSp = bfs2(N_UE, N_SP, ueMv2, spMv2, 10);

// Symmetry-reduced corner database: corner permutations up to the 16 UD symmetries x twist.
const cpSym = new Int32Array(N_CP).fill(-1); // class*16 + sym that maps the permutation to its class representative
const cpRep: number[] = [];
const cpStab: number[] = [];
{
  const cpConj = new Int32Array(N_CP * 16), q = new Array(8);
  for (let v = 0; v < N_CP; v++) {
    const p = permSet(v, 8, 0);
    for (let s = 0; s < 16; s++) {
      const A = SYM[s].cp, B = SYM[SYMINV[s]].cp;
      for (let i = 0; i < 8; i++) q[i] = A[p[B[i]]];
      cpConj[v * 16 + s] = permIdx(q, 0, 8, 0);
    }
  }
  for (let v = 0; v < N_CP; v++) {
    if (cpSym[v] >= 0) continue;
    const cls = cpRep.length;
    let stab = 0;
    for (let s = 0; s < 16; s++) {
      const w = cpConj[v * 16 + s];
      if (w === v) stab |= 1 << s;
      if (cpSym[w] < 0) cpSym[w] = cls * 16 + SYMINV[s];
    }
    cpRep.push(v);
    cpStab.push(stab);
  }
}
const twConj = new Uint16Array(N_TW * 16);
for (let t = 0; t < N_TW; t++) {
  const c = setTwist(t);
  for (let s = 0; s < 16; s++) twConj[t * 16 + s] = getTwist(conj(c, s));
}
const N_CC = cpRep.length;
const cornerDB = new Uint8Array(N_CC * N_TW).fill(255);
{
  const T = cornerDB, N = T.length;
  T[0] = 0;
  let filled = 1;
  for (let d = 0; filled < N; d++) {
    const backward = filled > N / 3;
    for (let i = 0; i < N; i++) {
      if (backward ? T[i] !== 255 : T[i] !== d) continue;
      const cls = (i / N_TW) | 0, tw = i - cls * N_TW, cp = cpRep[cls];
      for (let m = 0; m < 18; m++) {
        const cs = cpSym[cpMv[cp * 18 + m]];
        const c2 = cs >> 4, t2 = twConj[twMv[tw * 18 + m] * 16 + (cs & 15)], j = c2 * N_TW + t2;
        if (backward) {
          if (T[j] === d) {
            T[i] = d + 1;
            filled++;
            break;
          }
        } else if (T[j] === 255) {
          T[j] = d + 1;
          filled++;
          for (let st = cpStab[c2], s = 0; st; s++, st >>= 1) {
            if (!(st & 1)) continue;
            const k = c2 * N_TW + twConj[t2 * 16 + s];
            if (T[k] === 255) {
              T[k] = d + 1;
              filled++;
            }
          }
        }
      }
    }
  }
}

// Phase-1 database: (flip, UD-slice) up to the 16 UD symmetries x twist; exact distance to <U,D,R2,L2,F2,B2> up to 8,
// 9 meaning "at least 9" (search expanded through depth 7: a deeper table costs start-up time and, measured on the
// benchmark, changes no answer of the two-phase search).
const fsSym = new Int32Array(N_SL * N_FL).fill(-1); // raw slice*2048+flip -> class*16 + sym
const fsRep: number[] = [];
const fsStab: number[] = [];
{
  const S = SYM.slice(0, 16), SI = S.map((_, s) => SYM[SYMINV[s]]);
  const ep2 = new Array(12), eo2 = new Array(12);
  for (let r = 0; r < N_SL * N_FL; r++) {
    if (fsSym[r] >= 0) continue;
    const cls = fsRep.length, ep = setSlice(r >> 11).ep, eo = setFlip(r & 2047).eo;
    let stab = 0;
    for (let s = 0; s < 16; s++) {
      const A = S[s], B = SI[s];
      for (let i = 0; i < 12; i++) {
        const j = B.ep[i];
        ep2[i] = A.ep[ep[j]];
        eo2[i] = A.eo[ep[j]] ^ eo[j] ^ B.eo[i];
      }
      const r2 = (getSlice({ ep: ep2 } as Cc) << 11) | eo2.slice(0, 11).reduce((t, v) => t * 2 + v, 0);
      if (r2 === r) stab |= 1 << s;
      if (fsSym[r2] < 0) fsSym[r2] = cls * 16 + SYMINV[s];
    }
    fsRep.push(r);
    fsStab.push(stab);
  }
}
const N_FC = fsRep.length;
// Stored two bits an entry: min(distance, 9) mod 3 (3 = not reached yet while building). A move changes the distance by
// at most one, so the search recovers the exact value from its parent's (NEXT); the root's comes from p1Exact.
// Sorts non-negative integers below 2^28 (two 14-bit passes).
function radixSort(a: Int32Array) {
  const b = new Int32Array(a.length);
  for (const [src, dst, sh] of [[a, b, 0], [b, a, 14]] as [Int32Array, Int32Array, number][]) {
    const cnt = new Int32Array(16385);
    for (let i = 0; i < src.length; i++) cnt[((src[i] >> sh) & 16383) + 1]++;
    for (let i = 1; i <= 16384; i++) cnt[i] += cnt[i - 1];
    for (let i = 0; i < src.length; i++) dst[cnt[(src[i] >> sh) & 16383]++] = src[i];
  }
  return a;
}
const P1 = new Uint8Array((N_FC * N_TW + 3) >> 2).fill(255);
const P1X = new Uint8Array((N_FC * N_TW + 1) >> 1).fill(0x99); // exact min(distance, 9), four bits an entry
{
  // Level by level from a list sorted by entry: the entries of one class share their flip-slice move, so the
  // writes of a class and a move land in one 2187-entry block (cache friendly, this is what makes depth 9 affordable).
  let cur = new Int32Array([0]), n = 1;
  P1[0] = 0xfc;
  P1X[0] = 0x90;
  for (let d = 0; d < 8; d++) {
    const nxt = new Int32Array(d < 7 ? n * 14 + 100 : 0), v = (d + 1) % 3;
    let k = 0;
    for (let q = 0; q < n; ) {
      const cls = (cur[q] / N_TW) | 0, rep = fsRep[cls], sl = rep >> 11, fl = rep & 2047;
      let q2 = q;
      while (q2 < n && cur[q2] < (cls + 1) * N_TW) q2++;
      for (let m = 0; m < 18; m++) {
        const cs = fsSym[(slMv[sl * 18 + m] << 11) | flMv[fl * 18 + m]], c2 = cs >> 4, sy = cs & 15, base = c2 * N_TW;
        const stab = fsStab[c2] | 1;
        for (let x = q; x < q2; x++) {
          const t2 = twConj[twMv[(cur[x] - cls * N_TW) * 18 + m] * 16 + sy];
          for (let st = stab, s = 0; st; s++, st >>= 1) {
            if (!(st & 1)) continue;
            const j = base + (s ? twConj[t2 * 16 + s] : t2), sh = (j & 3) << 1, b = P1[j >> 2];
            if (((b >> sh) & 3) !== 3) continue;
            P1[j >> 2] = b ^ ((3 ^ v) << sh);
            P1X[j >> 1] = (P1X[j >> 1] & ~(15 << ((j & 1) << 2))) | ((d + 1) << ((j & 1) << 2));
            if (d < 7) nxt[k++] = j;
          }
        }
      }
      q = q2;
    }
    cur = radixSort(nxt.subarray(0, k));
    n = k;
  }
  for (let i = 0; i < P1.length; i++) {
    const b = P1[i];
    P1[i] = b ^ ((b & (b >> 1) & 0x55) * 3); // not reached: at least 9, stored as 9 mod 3 = 0
  }
}
const NEXT = new Int8Array(33); // NEXT[h*3 + stored] = the neighbour's value
for (let h = 0; h <= 10; h++) for (let v = 0; v < 3; v++) NEXT[h * 3 + v] = h + [0, 1, -1][(v - (h % 3) + 3) % 3];
const p1Get = (sl: number, fl: number, tw: number) => {
  const cs = fsSym[(sl << 11) | fl], j = (cs >> 4) * N_TW + twConj[tw * 16 + (cs & 15)];
  return (P1[j >> 2] >> ((j & 3) << 1)) & 3;
};
function p1Exact(sl: number, fl: number, tw: number): number {
  const cs = fsSym[(sl << 11) | fl], j = (cs >> 4) * N_TW + twConj[tw * 16 + (cs & 15)];
  return (P1X[j >> 1] >> ((j & 1) << 2)) & 15;
}
// ---------- search ----------
let nodes = 0, limit = 0;
let bestLen = 99, best: number[] = [];
let root: Cc = id();

function verify(c: Cc, seq: number[]) {
  let x = c;
  for (const m of seq) x = mul(x, MV[m]);
  return same(x, id());
}

const F1 = FM[1], F2m = FM[2];
// cp, then twist, flip, slice and exact phase-1 distance in each of the three frames.
function rootArgs(c: Cc) {
  const a = [getCP(c)];
  for (let k = 0; k < 3; k++) {
    const x = conj(c, FRAME[k]);
    a.push(getTwist(x), getFlip(x), getSlice(x), p1Exact(getSlice(x), getFlip(x), getTwist(x)));
  }
  return a;
}
// Two-phase search on cube y (UD frame): phase 1 reaches <U,D,R2,L2,F2,B2> in exactly k moves, phase 2 finishes.
// Solutions are mapped back to the original cube by back(seq).
let pre = 0, preWord: number[] = [], p1yStale = false;
const p1z = new Int8Array(40);
let p1y: Cc = id(), p1k = 0, p1back: (s: number[]) => number[] = (s) => s;
const p1path = new Int32Array(40), p2path = new Int32Array(40);
const ISP2 = ALL.map((m) => P2.indexOf(m));
// Moves allowed after a move of face lf (index lf + 1; 0 at the root): never the same face, and of two opposite faces
// only U before D, R before L, F before B.
const NEXTMOVES = Array.from({ length: 7 }, (_, i) => Int8Array.from(ALL.filter((m) => { const f = (m / 3) | 0; return f !== i - 1 && f !== i - 4; })));
function p1(g: number, lf: number, cp: number, t0: number, f0: number, s0: number, h0: number, t1: number, f1: number, s1: number, h1: number, t2: number, f2: number, s2: number, h2: number): void {
  if (g === p1k) {
    if (h0 === 0 && (g === 0 || ISP2[p1path[g - 1]] < 0)) phase2(lf);
    return;
  }
  const r = p1k - g - 1, R = bestLen - 2 - g - pre, mv = NEXTMOVES[lf + 1];
  const bt = t0 * 18, bs = s0 * 18, bf = f0 * 18, o = g * 18;
  let n = 0;
  for (let q = 0; q < mv.length; q++) {
    const m = mv[q];
    const nt0 = twMv[bt + m], ns0 = slMv[bs + m];
    if (twSl[nt0 * N_SL + ns0] > r) continue;
    const nf0 = flMv[bf + m];
    if (flSl[nf0 * N_SL + ns0] > r) continue;
    const cs = fsSym[(ns0 << 11) | nf0];
    BJ[o + n] = (cs >> 4) * N_TW + twConj[nt0 * 16 + (cs & 15)];
    BM[o + n] = m;
    BT[o + n] = nt0;
    BS[o + n] = ns0;
    BF[o + n++] = nf0;
  }
  for (let x = o; x < o + n; x++) BV[x] = P1[BJ[x] >> 2];
  for (let x = o; x < o + n; x++) {
    const nh0 = NEXT[h0 * 3 + ((BV[x] >> ((BJ[x] & 3) << 1)) & 3)];
    if (nh0 > r || (nh0 === 0 && r > 0)) continue;
    const m = BM[x], nt0 = BT[x], ns0 = BS[x], nf0 = BF[x];
    const ncp = cpMv[cp * 18 + m], cc = cpSym[ncp];
    if (cornerDB[(cc >> 4) * N_TW + twConj[nt0 * 16 + (cc & 15)]] > R) continue;
    const m1 = F1[m], nt1 = twMv[t1 * 18 + m1], ns1 = slMv[s1 * 18 + m1], nf1 = flMv[f1 * 18 + m1];
    let cs = fsSym[(ns1 << 11) | nf1];
    let j = (cs >> 4) * N_TW + twConj[nt1 * 16 + (cs & 15)];
    const nh1 = NEXT[h1 * 3 + ((P1[j >> 2] >> ((j & 3) << 1)) & 3)];
    if (nh1 > R) continue;
    const m2 = F2m[m], nt2 = twMv[t2 * 18 + m2], ns2 = slMv[s2 * 18 + m2], nf2 = flMv[f2 * 18 + m2];
    cs = fsSym[(ns2 << 11) | nf2];
    j = (cs >> 4) * N_TW + twConj[nt2 * 16 + (cs & 15)];
    const nh2 = NEXT[h2 * 3 + ((P1[j >> 2] >> ((j & 3) << 1)) & 3)];
    if (nh2 > R) continue;
    p1path[g] = m;
    nodes++;
    p1(g + 1, (m / 3) | 0, ncp, nt0, nf0, ns0, nh0, nt1, nf1, ns1, nh1, nt2, nf2, ns2, nh2);
    if (nodes > limit || p1k >= bestLen) return;
  }
}
const BJ = new Int32Array(40 * 18), BM = new Int8Array(40 * 18), BT = new Int16Array(40 * 18), BS = new Int16Array(40 * 18), BF = new Int16Array(40 * 18), BV = new Uint8Array(40 * 18);
let p2max = 0;
function phase2(lf: number) {
  if (p1yStale) {
    p1y = toCc(p1z);
    p1yStale = false;
  }
  let c = p1y;
  for (let i = 0; i < p1k; i++) c = mul(c, MV[p1path[i]]);
  const cp = getCP(c), ue = getUE(c), sp = getSP(c);
  const h = Math.max(cpSp[cp * N_SP + sp], ueSp[ue * N_SP + sp]);
  const lim = Math.min(bestLen - 1 - p1k - pre, 18);
  for (p2max = h; p2max <= lim; p2max++) {
    if (p2(0, lf, cp, ue, sp)) {
      const seq = p1back([...p1path.subarray(0, p1k), ...p2path.subarray(0, p2max), ...preWord]);
      if (verify(root, seq) && seq.length < bestLen) {
        bestLen = seq.length;
        best = seq;
      }
      return;
    }
  }
}
function p2(g: number, lf: number, cp: number, ue: number, sp: number): boolean {
  if (g === p2max) return cp === 0 && ue === 0 && sp === 0;
  const r = p2max - g - 1;
  for (let k = 0; k < 10; k++) {
    const m = P2[k], face = (m / 3) | 0;
    if (face === lf || face === lf - 3) continue;
    const nsp = spMv2[sp * 10 + k], ncp = cpMv2[cp * 10 + k];
    if (cpSp[ncp * N_SP + nsp] > r) continue;
    const nue = ueMv2[ue * 10 + k];
    if (ueSp[nue * N_SP + nsp] > r) continue;
    nodes++;
    p2path[g] = m;
    if (p2(g + 1, face, ncp, nue, nsp)) return true;
  }
  return false;
}
// The six views: three axes, cube and inverse. back() turns a view's solution into the original cube's.
function views(c: Cc) {
  const out: { y: Cc; back: (s: number[]) => number[] }[] = [];
  for (let k = 0; k < 3; k++) {
    const binv = FM[k].map((_, m) => FM[k].indexOf(m));
    out.push({ y: conj(c, FRAME[k]), back: (s) => s.map((m) => binv[m]) });
    out.push({ y: conj(inv(c), FRAME[k]), back: (s) => s.map((m) => INVM(binv[m])).reverse() });
  }
  return out;
}
// Scrambles are 16 to 18 moves and par is two under, so any solution of 14 moves or fewer already scores in full.
const PAR_FLOOR = 14;
function twoPhase(c: Cc, budget: number, maxK = 30) {
  root = c;
  limit = nodes + budget;
  const vs = views(c), args = vs.map((v) => rootArgs(v.y));
  for (p1k = 0; p1k < Math.min(bestLen, maxK); p1k++) {
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i], a = args[i];
      p1y = v.y;
      p1yStale = false;
      p1back = v.back;
      p1(0, -1, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12]);
      if (nodes > limit || bestLen <= PAR_FLOOR) return;
    }
  }
}

// The search budget, in nodes of a set of 10 cubes: work, never time, so every run writes the same bytes. Cubes share
// it in order; what one cube leaves unused passes to the rest.
const BUDGET = 52_000_000;

// Pre-moves of up to PMAX moves (words of one view: 624,124 at most, the first move kept off <U,D,R2,L2,F2,B2>).
const PMAX = 5, NW = 624124;
// Typed cubie: cp 0-7, co 8-15, ep 16-27, eo 28-39.
const MVT = MV.map((m) => Int8Array.from([...m.cp, ...m.co, ...m.ep, ...m.eo]));
const SLMASK = new Int16Array(4096);
for (let msk = 0; msk < 4096; msk++) {
  let a = 0, x = 0;
  for (let j = 11; j >= 0; j--) if ((msk >> j) & 1) a += Cnk(11 - j, ++x);
  SLMASK[msk] = a;
}
function premul(dst: Int8Array, M: Int8Array, z: Int8Array) {
  for (let i = 0; i < 8; i++) {
    const c = z[i];
    dst[i] = M[c];
    const o = M[8 + c] + z[8 + i];
    dst[8 + i] = o >= 3 ? o - 3 : o;
  }
  for (let i = 0; i < 12; i++) {
    const e = z[16 + i];
    dst[16 + i] = M[16 + e];
    dst[28 + i] = M[28 + e] ^ z[28 + i];
  }
}
// Exact phase-1 distance of a typed cube whose table entry reads 9 ("at least 9"): 9 when a move reaches 8, else 10.
function above8(z: Int8Array) {
  let tw = 0, fl = 0, msk = 0;
  for (let i = 0; i < 7; i++) tw = tw * 3 + z[8 + i];
  for (let i = 0; i < 11; i++) fl = fl * 2 + z[28 + i];
  for (let i = 0; i < 12; i++) if (z[16 + i] >= 8) msk |= 1 << i;
  const sl = SLMASK[msk];
  for (let m = 0; m < 18; m++) if (p1Exact(slMv[sl * 18 + m], flMv[fl * 18 + m], twMv[tw * 18 + m]) <= 8) return 9;
  return 10;
}
// Index of a typed cube's entry in the phase-1 tables.
function zIdx(z: Int8Array) {
  let tw = 0, fl = 0, msk = 0;
  for (let i = 0; i < 7; i++) tw = tw * 3 + z[8 + i];
  for (let i = 0; i < 11; i++) fl = fl * 2 + z[28 + i];
  for (let i = 0; i < 12; i++) if (z[16 + i] >= 8) msk |= 1 << i;
  const cs = fsSym[(SLMASK[msk] << 11) | fl];
  return (cs >> 4) * N_TW + twConj[tw * 16 + (cs & 15)];
}
const toCc = (z: Int8Array): Cc => ({ cp: Array.from(z.subarray(0, 8)), co: Array.from(z.subarray(8, 16)), ep: Array.from(z.subarray(16, 28)), eo: Array.from(z.subarray(28, 40)) });
const fromCc = (c: Cc) => Int8Array.from([...c.cp, ...c.co, ...c.ep, ...c.eo]);
function tmul(d: Int8Array, A: Int8Array, B: Int8Array) {
  for (let i = 0; i < 8; i++) {
    const c = B[i];
    d[i] = A[c];
    const o = A[8 + c] + B[8 + i];
    d[8 + i] = o >= 3 ? o - 3 : o;
  }
  for (let i = 0; i < 12; i++) {
    const e = B[16 + i];
    d[16 + i] = A[16 + e];
    d[28 + i] = A[28 + e] ^ B[28 + i];
  }
}
const FS = [1, 2].map((k) => [fromCc(SYM[FRAME[k]]), fromCc(SYM[SYMINV[FRAME[k]]])]);
const TA = new Int8Array(40), TB = new Int8Array(40), TQ = new Int8Array(8);
// rootArgs of a typed cube: cp, then twist, flip, slice and exact phase-1 distance in each frame.
function rootArgsT(z: Int8Array, a: number[]) {
  for (let i = 0; i < 8; i++) TQ[i] = z[i];
  let r = 0;
  for (let i = 0; i < 8; i++) {
    let k = 0;
    for (let j = i + 1; j < 8; j++) if (TQ[j] < TQ[i]) k++;
    r = r * (8 - i) + k;
  }
  a[0] = r;
  for (let f = 0; f < 3; f++) {
    let x = z;
    if (f) {
      tmul(TA, FS[f - 1][0], z);
      tmul(TB, TA, FS[f - 1][1]);
      x = TB;
    }
    let tw = 0, fl = 0, msk = 0;
    for (let i = 0; i < 7; i++) tw = tw * 3 + x[8 + i];
    for (let i = 0; i < 11; i++) fl = fl * 2 + x[28 + i];
    for (let i = 0; i < 12; i++) if (x[16 + i] >= 8) msk |= 1 << i;
    const sl = SLMASK[msk];
    a[1 + 4 * f] = tw;
    a[2 + 4 * f] = fl;
    a[3 + 4 * f] = sl;
    a[4 + 4 * f] = p1Exact(sl, fl, tw);
  }
  return a;
}
// Sandwich search: a solution u g v of view y, g in <U,D,R2,L2,F2,B2>, v a word of up to PMAX moves taken as a
// pre-move (v y u g = I). Work W = |u| + |v| grows by one each round over every view and every v.
function sandwich(c: Cc, budget: number) {
  root = c;
  limit = nodes + budget;
  const vs = views(c);
  const stk = Array.from({ length: PMAX + 1 }, () => new Int8Array(40));
  const E = vs.map((v) => {
    const words = new Int32Array(NW), lens = new Uint8Array(NW), hs = new Uint8Array(NW), idx = new Int32Array(NW);
    let n = 0;
    stk[0].set(fromCc(v.y));
    const rec = (d: number, w: number, first: number) => {
      // w holds the word, its first move in the low five bits
      if (d === 0 || ISP2[first] < 0) {
        words[n] = w;
        lens[n] = d;
        idx[n++] = zIdx(stk[d]);
      }
      if (d === PMAX) return;
      for (let m = 0; m < 18; m++) {
        if (d) {
          const f = (m / 3) | 0, nf = (first / 3) | 0;
          if (nf === f || nf === f - 3) continue;
        }
        premul(stk[d + 1], MVT[m], stk[d]);
        rec(d + 1, w * 32 + m, m);
      }
    };
    rec(0, 0, -1);
    // the table reads in a pass of their own, so the processor overlaps them
    for (let e = 0; e < n; e++) hs[e] = (P1X[idx[e] >> 1] >> ((idx[e] & 1) << 2)) & 15;
    // entries in order of the least work W = |v| + h at which they can first be used
    const cnt = new Int32Array(PMAX + 11);
    for (let e = 0; e < n; e++) cnt[lens[e] + hs[e] + 1]++;
    for (let q = 1; q < cnt.length; q++) cnt[q] += cnt[q - 1];
    const ord = new Int32Array(n);
    for (let e = 0; e < n; e++) ord[cnt[lens[e] + hs[e]]++] = e;
    return { words, lens, hs, n, ord };
  });
  const z = new Int8Array(40), z2 = new Int8Array(40), AR = new Array(13).fill(0);
  for (let W = 0; W < bestLen; W++) {
    for (let i = 0; i < vs.length; i++) {
      const { words, lens, hs, n, ord } = E[i];
      for (let x = 0; x < n; x++) {
        const e = ord[x], p = lens[e], k = W - p;
        if (k < hs[e]) {
          if (k < hs[e] - (hs[e] === 10 ? 1 : 0)) break; // sorted by |v| + stored h; a 10 was stored as 9
          continue;
        }
        // rebuild v y from the word (first move in the low bits)
        const w = words[e], v: number[] = [];
        for (let q = 0, x = w; q < p; q++, x = Math.floor(x / 32)) v.push(x % 32);
        z.set(fromCc(vs[i].y));
        for (let q = p - 1; q >= 0; q--) {
          premul(z2, MVT[v[q]], z);
          z.set(z2);
        }
        if (hs[e] === 9 && above8(z) === 10) {
          hs[e] = 10;
          continue;
        }
        const a = rootArgsT(z, AR), cs = cpSym[a[0]];
        nodes++;
        if (Math.max(a[8], a[12], cornerDB[(cs >> 4) * N_TW + twConj[a[1] * 16 + (cs & 15)]]) > bestLen - 1 - p) continue;
        p1k = k;
        pre = p;
        preWord = v;
        p1z.set(z);
        p1yStale = true;
        p1back = vs[i].back;
        p1(0, -1, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12]);
        if (nodes > limit || bestLen <= PAR_FLOOR) return;
      }
    }
  }
}

function main() {
  const ids = readdirSync(I).sort();
  let pool = (BUDGET * ids.length) / 10;
  for (let k = 0; k < ids.length; k++) {
    const c = parseCube(readFileSync(join(I, ids[k], 'cube.txt'), 'utf8').trim());
    const n0 = nodes;
    best = [];
    bestLen = 99;
    twoPhase(c, 20000);
    sandwich(c, pool / (ids.length - k) - (nodes - n0));
    if (best.length === 0) twoPhase(c, Infinity); // never needed in practice: the first solutions come within a few thousand nodes
    pool -= nodes - n0;
    mkdirSync(join(O, ids[k]), { recursive: true });
    writeFileSync(join(O, ids[k], 'solution.txt'), best.map(NAME).join(' ') + '\n');
  }
}

// ---------- facelets ----------
function parseCube(s: string): Cc {
  const F = (face: string, n: number) => 9 * 'URFDLB'.indexOf(face) + n - 1;
  const CF = [[F('U', 9), F('R', 1), F('F', 3)], [F('U', 7), F('F', 1), F('L', 3)], [F('U', 1), F('L', 1), F('B', 3)], [F('U', 3), F('B', 1), F('R', 3)], [F('D', 3), F('F', 9), F('R', 7)], [F('D', 1), F('L', 9), F('F', 7)], [F('D', 7), F('B', 9), F('L', 7)], [F('D', 9), F('R', 9), F('B', 7)]];
  const EF = [[F('U', 6), F('R', 2)], [F('U', 8), F('F', 2)], [F('U', 4), F('L', 2)], [F('U', 2), F('B', 2)], [F('D', 6), F('R', 8)], [F('D', 2), F('F', 8)], [F('D', 4), F('L', 8)], [F('D', 8), F('B', 8)], [F('F', 6), F('R', 4)], [F('F', 4), F('L', 6)], [F('B', 6), F('L', 4)], [F('B', 4), F('R', 6)]];
  const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'], EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
  const c = id();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    const t = s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]];
    c.cp[i] = CC.findIndex((x) => x[0] === t[0] && x[1] === t[1] && x[2] === t[2]);
    c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const t = s[EF[i][0]] + s[EF[i][1]];
    let j = EC.indexOf(t), o = 0;
    if (j < 0) {
      j = EC.indexOf(t[1] + t[0]);
      o = 1;
    }
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

main();
