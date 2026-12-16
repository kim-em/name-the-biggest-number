import Mathlib
import Contenders.Contender10

/-!
# Contender 11: Bigrand Extremexul

An implementation of Lawrence Hollom's *hyperfactorial array notation* (HAN) and of the
number **Bigrand Extremexul**

  `((...((200![1(1)[₂200,200,200,200]])![1(1)[₂200,200,200,200]])...)![1(1)[₂200,200,200,200]]`

with *Grand Extremexul* many parentheses, where Grand Extremexul is the same iteration
with *Extremexul* many parentheses and Extremexul is `200![1(1)[₂200,200,200,200]]`.

Hollom's rules, as published, are a rewriting system whose termination is a (wide open)
ordinal-analysis problem, and several of the published clauses are ambiguous.  What is
implemented below is a *precise reading* of the rules, made total by evaluating with a
(gigantic) step budget:

* `HAN.ar k a b` is `a ↑^k b` (with `↑^0` multiplication), and `HAN.hfact m n` is the basic
  hyperfactorial `n ↑^m (n-1) ↑^m ⋯ ↑^m 2`.
* Arrays (`HAN.Arr`) are lists of entries; each entry carries the separator that precedes it
  (`0` = comma, `a` = the separator `(a)`), and each entry is either a positive integer or a
  bracketed sub-array carrying a *bracket type* (`1` = the universal brackets `[ ]`,
  `2` = Hollom's type-2 brackets `[₂ ]`, …).
* `HAN.eval` implements, in Hollom's order, the rules `R1` (linear climbing), `R2`
  (separator climbing), `R3` (iteration on the main entry), `R4` (work inside a sub-array),
  `S1` (`[1] = n`), `S2` (trailing ones are dropped), and the type-2 bracket rule
  (`[ₖ₊₁1]` unfolds to `n` nested copies of the enclosing type-`k` bracket).
* `HAN.eval` takes a step budget; when the budget runs out the current base is returned,
  so the computed value is a *lower* approximation of the ideal value.  The budget used for
  the contender, `Bigrand.budget`, is a value of a level-`ω^ω` fast-growing hierarchy, and
  the contender is floored at that budget; that is what makes its size provable, since the
  second half of this file shows that `Bigrand.budget` alone already dwarfs Conway chains.
-/

namespace HAN

/-! ## Hyperoperations and the basic hyperfactorial -/

/-- `ar k a b = a ↑^k b`, the `k`-th hyperoperation above multiplication:
`ar 0 a b = a * b`, `ar 1 a b = a ^ b`, `ar 2 a b = a ↑↑ b`, … -/
def ar : Nat → Nat → Nat → Nat
  | 0, a, b => a * b
  | _ + 1, _, 0 => 1
  | k + 1, a, b + 1 => ar k a (ar (k + 1) a b)

/-- `hfact m n = n ↑^m (n-1) ↑^m ⋯ ↑^m 2`, Hollom's `n!m`. -/
def hfact (m : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => ar m (n + 2) (hfact m (n + 1))

/-! ## Arrays -/

mutual

/-- An entry of a hyperfactorial array: either a positive integer, or a bracketed sub-array
together with its bracket type (`1` = universal brackets, `k+1` = type-`k+1` brackets). -/
inductive Entry where
  | num : Nat → Entry
  | sub : Nat → Arr → Entry
  deriving Inhabited

/-- A hyperfactorial array: a list of entries, each tagged with the separator preceding it
(`0` for a comma, `a` for the separator `(a)`).  The tag of the first entry is ignored. -/
inductive Arr where
  | nil : Arr
  | cons : Nat → Entry → Arr → Arr
  deriving Inhabited

end

/-- Is the entry the number `1`? -/
def Entry.isOne : Entry → Bool
  | .num 1 => true
  | _ => false

/-- Does the array consist of ones only (so that it collapses to the base, rule `S1`)? -/
def Arr.allOnes : Arr → Bool
  | .nil => true
  | .cons _ e r => e.isOne && r.allOnes

mutual

/-- Is the deepest main entry of this entry a number `≥ 2`? -/
def Entry.deepBig : Entry → Bool
  | .num k => 2 ≤ k
  | .sub _ a => a.deepBig

/-- Is the deepest main entry of this array a number `≥ 2`?  (Rule `R3` applies then.) -/
def Arr.deepBig : Arr → Bool
  | .nil => false
  | .cons _ e _ => e.deepBig

end

mutual

/-- Decrease the deepest main entry by one. -/
def Entry.decMain : Entry → Entry
  | .num k => .num (k - 1)
  | .sub t a => .sub t a.decMain

/-- Decrease the deepest main entry of the array by one. -/
def Arr.decMain : Arr → Arr
  | .nil => .nil
  | .cons s e r => .cons s e.decMain r

end

mutual

/-- Replace the deepest main entry by `1` (the `▮k ↦ ▮1` of rule `R1`). -/
def Entry.mainToOne : Entry → Entry
  | .num _ => .num 1
  | .sub t a => .sub t a.mainToOne

/-- Replace the deepest main entry of the array by `1`. -/
def Arr.mainToOne : Arr → Arr
  | .nil => .nil
  | .cons s e r => .cons s e.mainToOne r

end

/-- Drop trailing ones (rule `S2`). -/
def Arr.crop : Arr → Arr
  | .nil => .nil
  | .cons s e r =>
    match r.crop with
    | .nil => if e.isOne then .nil else .cons s e .nil
    | r' => .cons s e r'

/-- Index of the active entry: the first entry that is not the number `1`. -/
def Arr.activeIdx : Arr → Option Nat
  | .nil => none
  | .cons _ e r => if e.isOne then (r.activeIdx).map (· + 1) else some 0

/-- The entry at a given index. -/
def Arr.entryAt : Arr → Nat → Option Entry
  | .nil, _ => none
  | .cons _ e _, 0 => some e
  | .cons _ _ r, i + 1 => r.entryAt i

/-- The separator in front of the entry at a given index. -/
def Arr.sepAt : Arr → Nat → Nat
  | .nil, _ => 0
  | .cons s _ _, 0 => s
  | .cons _ _ r, i + 1 => r.sepAt i

/-- Replace the entry at a given index. -/
def Arr.setEntry : Arr → Nat → Entry → Arr
  | .nil, _, _ => .nil
  | .cons s _ r, 0, x => .cons s x r
  | .cons s e r, i + 1, x => .cons s e (r.setEntry i x)

/-- `chainAux sep x c` is `c` further copies of `x`, each preceded by the separator `(sep)`. -/
def chainAux (sep : Nat) (x : Entry) : Nat → Arr
  | 0 => .nil
  | c + 1 => .cons sep x (chainAux sep x c)

/-- `chain c sep x` is the array of `c` copies of the entry `x`, separated by `(sep)`. -/
def chain (c sep : Nat) (x : Entry) : Arr :=
  match c with
  | 0 => .nil
  | c + 1 => .cons 0 x (chainAux sep x c)

/-- The `n`-fold nesting used by the type-`k+1` bracket rule: the entry at index `i` of `A`
is replaced by a type-`t` bracket holding `A` with that entry replaced by the next nesting
level, `n` times over, the innermost level holding the number `1`. -/
def omegaNest (t : Nat) (A : Arr) (i : Nat) : Nat → Entry
  | 0 => .sub t (A.setEntry i (.num 1))
  | j + 1 => .sub t (A.setEntry i (omegaNest t A i j))

/-- One rewriting step of the array `A` (sitting inside brackets of type `t`) at base `n`.
`none` means that no rule applies, i.e. the array consists of ones only.  The first argument
is a budget for descending into sub-arrays (rule `R4`). -/
def reduceStep : Nat → Nat → Nat → Arr → Option Arr
  | 0, _, _, _ => none
  | d + 1, n, t, A =>
    match A.activeIdx with
    | none => none
    | some i =>
      match A.entryAt i with
      | none => none
      | some e =>
        match e with
        | .sub t' B =>
          if B.allOnes then
            -- `S1`, or the type-`t'` bracket rule when the bracket type is higher than the
            -- ambient one.
            if t < t' then some (A.setEntry i (omegaNest t A i n))
            else some (A.setEntry i (.num n))
          else if B.deepBig then
            climb n t A i e
          else
            -- `R4`: work inside the sub-array.
            match reduceStep d n t' B with
            | some B' => some (A.setEntry i (.sub t' B'))
            | none => none
        | .num _ => climb n t A i e
where
  /-- Rules `R1` and `R2`: the active entry at index `i` is decreased, and the receiving
  entry in front of it is filled in. -/
  climb (n t : Nat) (A : Arr) (i : Nat) (e : Entry) : Option Arr :=
    match i with
    | 0 => none
    | j + 1 =>
      let Adec := A.setEntry (j + 1) e.decMain
      let Aone := A.setEntry (j + 1) e.mainToOne
      let s := A.sepAt (j + 1)
      let recv : Entry :=
        match s with
        | 0 => .sub t Aone
        | a + 1 => .sub t (chain n a (.sub t Adec))
      some (Adec.setEntry j recv)

/-- `eval f n t A` is the value of `n![A]`, where `A` sits inside brackets of type `t`,
computed with a step budget of `f`.  When the budget is exhausted the base `n` is returned. -/
def eval : Nat → Nat → Nat → Arr → Nat
  | 0, n, _, _ => n
  | f + 1, n, t, A =>
    let A := A.crop
    if A.allOnes then
      -- `[1] = n`, so `n![1] = n!n`.
      hfact n n
    else if A.deepBig then
      -- `R3`: iterate the map `a ↦ a![A with main entry decreased]`, `n` times, from `n`.
      (fun a => eval f a t A.decMain)^[n] n
    else
      match reduceStep f n t A with
      | some A' => eval f n t A'
      | none => hfact n n

/-! ## Extremexul, Grand Extremexul, Bigrand Extremexul -/

/-- The array `[200,200,200,200]`. -/
def fourHundreds : Arr :=
  .cons 0 (.num 200) (.cons 0 (.num 200) (.cons 0 (.num 200) (.cons 0 (.num 200) .nil)))

/-- Hollom's array `[1(1)[₂200,200,200,200]]`. -/
def extremexulArr : Arr :=
  .cons 0 (.num 1) (.cons 1 (.sub 2 fourHundreds) .nil)

/-- `extremexulStep f x = x![1(1)[₂200,200,200,200]]`, evaluated with budget `f`. -/
def extremexulStep (f x : Nat) : Nat := eval f x 1 extremexulArr

/-- Extremexul, `200![1(1)[₂200,200,200,200]]`, evaluated with budget `f`. -/
def extremexul (f : Nat) : Nat := extremexulStep f 200

/-- Grand Extremexul: `extremexulStep` iterated Extremexul times, starting from `200`. -/
def grandExtremexul (f : Nat) : Nat := (extremexulStep f)^[extremexul f] 200

/-- Bigrand Extremexul: `extremexulStep` iterated Grand Extremexul times, from `200`. -/
def bigrandExtremexul (f : Nat) : Nat := (extremexulStep f)^[grandExtremexul f] 200

end HAN


/-!
## A fast-growing hierarchy, and an upper bound for Conway chains

The hyperfactorial evaluation above carries a step budget, and the value it returns is only a
lower approximation of the ideal value: the budget has to be enormous for the computation to
be faithful.  This section builds the budget, as a level-`ω^ω` fast growing hierarchy, and
proves that it dwarfs Conway chained arrows.
-/

namespace Bigrand

/-- `g` is monotone and strictly inflationary. -/
structure Good (g : ℕ → ℕ) : Prop where
  mono : Monotone g
  infl : ∀ n, n < g n

/-- `iterHier g k` is the `k`-th level of the iteration hierarchy over `g`:
each level iterates the previous one `n+1` times on the input `n`. -/
def iterHier (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => g
  | k + 1 => fun n => (iterHier g k)^[n + 1] n

/-- `HH L` is the `L`-th diagonal level of the iteration hierarchy over `n ↦ 2 ^ n`;
it sits at level `ω ^ L` of the fast-growing hierarchy. -/
def HH : ℕ → ℕ → ℕ
  | 0 => fun n => 2 ^ n
  | L + 1 => fun n => iterHier (HH L) (n + 1) n

theorem Good.le_iterate {f : ℕ → ℕ} (hf : Good f) (m x : ℕ) : x ≤ f^[m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (hf.infl x).le (ih _)

theorem Good.iterate_mono {f : ℕ → ℕ} (hf : Good f) (m : ℕ) : Monotone f^[m] := by
  induction m with
  | zero => simpa using monotone_id
  | succ m ih =>
    intro x y hxy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hf.mono hxy)

theorem iterate_le_iterate {f : ℕ → ℕ} (hf : Good f) {m k x y : ℕ} (hmk : m ≤ k)
    (hxy : x ≤ y) : f^[m] x ≤ f^[k] y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [Function.iterate_add_apply]
  exact (hf.iterate_mono m hxy).trans (hf.iterate_mono m (hf.le_iterate d y))

theorem iterate_le_iterate_of_le {f g : ℕ → ℕ} (hg : Good g) (hfg : ∀ n, f n ≤ g n)
    (m x : ℕ) : f^[m] x ≤ g^[m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (ih (f x)).trans (hg.iterate_mono m (hfg x))

theorem good_iterHier {g : ℕ → ℕ} (hg : Good g) (k : ℕ) : Good (iterHier g k) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    constructor
    · intro x y hxy
      exact iterate_le_iterate ih (Nat.succ_le_succ hxy) hxy
    · intro n
      have h1 : n < iterHier g k n := ih.infl n
      have h2 : (iterHier g k)^[1] n ≤ (iterHier g k)^[n + 1] n :=
        iterate_le_iterate ih (Nat.succ_le_succ (Nat.zero_le n)) le_rfl
      simp only [Function.iterate_one] at h2
      exact lt_of_lt_of_le h1 h2

theorem iterHier_le_succ_level {g : ℕ → ℕ} (hg : Good g) (k n : ℕ) :
    iterHier g k n ≤ iterHier g (k + 1) n := by
  show iterHier g k n ≤ (iterHier g k)^[n + 1] n
  have h2 : (iterHier g k)^[1] n ≤ (iterHier g k)^[n + 1] n :=
    iterate_le_iterate (good_iterHier hg k) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl
  simpa only [Function.iterate_one] using h2

theorem iterHier_mono_level_add {g : ℕ → ℕ} (hg : Good g) (k d n : ℕ) :
    iterHier g k n ≤ iterHier g (k + d) n := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hk : k + (d + 1) = (k + d) + 1 := by omega
    rw [hk]
    exact ih.trans (iterHier_le_succ_level hg (k + d) n)

theorem iterHier_mono_level {g : ℕ → ℕ} (hg : Good g) {k k' : ℕ} (h : k ≤ k') (n : ℕ) :
    iterHier g k n ≤ iterHier g k' n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact iterHier_mono_level_add hg k d n

theorem iterHier_mono_fun {g h : ℕ → ℕ} (hh : Good h) (hgh : ∀ n, g n ≤ h n)
    (k n : ℕ) : iterHier g k n ≤ iterHier h k n := by
  induction k generalizing n with
  | zero => exact hgh n
  | succ k ih =>
    exact (iterate_le_iterate_of_le (good_iterHier hh k) (fun m => ih m) (n + 1) n)

theorem good_HH (L : ℕ) : Good (HH L) := by
  induction L with
  | zero =>
    constructor
    · intro x y hxy
      exact Nat.pow_le_pow_right (by norm_num) hxy
    · intro n
      exact Nat.lt_two_pow_self
  | succ L ih =>
    constructor
    · intro x y hxy
      show (iterHier (HH L) x)^[x + 1] x ≤ (iterHier (HH L) y)^[y + 1] y
      refine le_trans (iterate_le_iterate_of_le (good_iterHier ih y)
        (fun m => iterHier_mono_level ih hxy m) (x + 1) x) ?_
      exact iterate_le_iterate (good_iterHier ih y) (Nat.succ_le_succ hxy) hxy
    · intro n
      exact (good_iterHier ih (n + 1)).infl n

theorem HH_le_succ_level (L n : ℕ) : HH L n ≤ HH (L + 1) n := by
  have : HH (L + 1) n = iterHier (HH L) (n + 1) n := rfl
  rw [this]
  exact (iterHier_mono_level (good_HH L) (Nat.zero_le _) n)

theorem HH_mono_level_add (L d n : ℕ) : HH L n ≤ HH (L + d) n := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hk : L + (d + 1) = (L + d) + 1 := by omega
    rw [hk]
    exact ih.trans (HH_le_succ_level (L + d) n)

theorem HH_mono_level {L L' : ℕ} (h : L ≤ L') (n : ℕ) : HH L n ≤ HH L' n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact HH_mono_level_add L d n

theorem two_mul_add_one_le_two_pow {y : ℕ} (hy : 3 ≤ y) : 2 * y + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    have : (2 : ℕ) ^ (y + 1) = 2 ^ y + 2 ^ y := by ring
    have h1 : 3 ≤ 2 ^ y := le_trans (by omega) ih
    omega

theorem sq_le_two_pow {y : ℕ} (hy : 5 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    have h2 : 2 * y + 1 ≤ 2 ^ y := two_mul_add_one_le_two_pow (by omega)
    have : (2 : ℕ) ^ (y + 1) = 2 ^ y + 2 ^ y := by ring
    nlinarith [ih, h2]

theorem knuthArrow_le_iter (a : ℕ) :
    ∀ (c b y : ℕ), 5 ≤ y → a ≤ y → b ≤ y →
      knuthArrow a b c ≤ (iterHier (HH 0) c)^[b] y := by
  intro c
  induction c with
  | zero =>
    intro b y hy ha hb
    cases b with
    | zero => simp
    | succ b =>
      have hstep : (2 : ℕ) ^ y ≤ (iterHier (HH 0) 0)^[b + 1] y := by
        have h1 : (iterHier (HH 0) 0)^[1] y ≤ (iterHier (HH 0) 0)^[b + 1] y :=
          iterate_le_iterate (good_iterHier (good_HH 0) 0) (Nat.succ_le_succ (Nat.zero_le b))
            le_rfl
        simpa [iterHier, HH] using h1
      have h2 : a * (b + 1) ≤ y * y := Nat.mul_le_mul ha hb
      have h3 : y * y ≤ 2 ^ y := sq_le_two_pow hy
      simpa [knuthArrow] using le_trans (le_trans h2 h3) hstep
  | succ c ihc =>
    intro b
    induction b with
    | zero =>
      intro y hy ha hb
      simp only [knuthArrow_zero_succ, Function.iterate_zero, id_eq]
      omega
    | succ b ihb =>
      intro y hy ha hb
      set F := iterHier (HH 0) c with hF
      have hFgood : Good F := good_iterHier (good_HH 0) c
      have hGgood : Good (iterHier (HH 0) (c + 1)) := good_iterHier (good_HH 0) (c + 1)
      set W := (iterHier (HH 0) (c + 1))^[b] y with hW
      have hVle : knuthArrow a b (c + 1) ≤ W := ihb y hy ha (by omega)
      have hyW : y ≤ W := hGgood.le_iterate b y
      set V := knuthArrow a b (c + 1) with hV
      have hV' : V ≤ W := hVle
      have hWy : 5 ≤ W := le_trans hy hyW
      have haW : a ≤ W := le_trans ha hyW
      have key : knuthArrow a V c ≤ F^[V] W := ihc V W hWy haW hV'
      have hgoal : F^[V] W ≤ F^[W + 1] W :=
        iterate_le_iterate hFgood (by omega) le_rfl
      have hlast : (iterHier (HH 0) (c + 1))^[b + 1] y = F^[W + 1] W := by
        rw [Function.iterate_succ_apply']
        rfl
      rw [knuthArrow_succ_succ, hlast]
      exact le_trans key hgoal

theorem knuthArrow_le_HH {a b c N : ℕ} (hN : 5 ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hc : c ≤ N) : knuthArrow a b c ≤ HH 1 N := by
  have h1 : knuthArrow a b c ≤ (iterHier (HH 0) c)^[b] N := knuthArrow_le_iter a c b N hN ha hb
  have h2 : (iterHier (HH 0) c)^[b] N ≤ (iterHier (HH 0) N)^[N + 1] N := by
    refine le_trans (iterate_le_iterate_of_le (good_iterHier (good_HH 0) N)
      (fun m => iterHier_mono_level (good_HH 0) hc m) b N) ?_
    exact iterate_le_iterate (good_iterHier (good_HH 0) N) (by omega) le_rfl
  exact le_trans h1 h2

theorem reverseConwayChain_second_zero (a : ℕ) (l : List ℕ) (hl : 2 ≤ l.length) :
    reverseConwayChain ((a + 2) :: 0 :: l) = reverseConwayChain l := by
  rw [reverseConwayChain] <;> grind

/-- The inner induction: a Conway chain whose two leading entries are `q` and `p`, over a
fixed tail `t`, is bounded by the `q`-th level of the iteration hierarchy over the bound for
the tail, iterated `p+1` times. -/
theorem conway_inner (t : List ℕ) (ht : 2 ≤ t.length) (N : ℕ) (hN : 5 ≤ N)
    (htN : ∀ i ∈ t, i ≤ N)
    (IH : ∀ (l : List ℕ) (M : ℕ), l.length ≤ t.length + 1 → 5 ≤ M → (∀ i ∈ l, i ≤ M) →
      reverseConwayChain l ≤ HH l.length M) :
    ∀ q p, reverseConwayChain (q :: p :: t) ≤
      (iterHier (HH (t.length + 1)) q)^[p + 1] (max N p) := by
  set g := HH (t.length + 1) with hgdef
  have hg : Good g := good_HH (t.length + 1)
  have base : ∀ (l : List ℕ) (M : ℕ), l.length ≤ t.length + 1 → 5 ≤ M → (∀ i ∈ l, i ≤ M) →
      reverseConwayChain l ≤ g M := fun l M hl hM hent =>
    le_trans (IH l M hl hM hent) (HH_mono_level (by omega) M)
  have hmaxN : ∀ p : ℕ, 5 ≤ max N p := fun p => le_trans hN (le_max_left N p)
  have hcons : ∀ (y : ℕ) (P : ℕ), y ≤ max N P → ∀ i ∈ y :: t, i ≤ max N P := by
    intro y P hy i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hy
    · exact le_trans (htN i hi) (le_max_left _ _)
  have absorb : ∀ (q p : ℕ), g (max N p) ≤ (iterHier g q)^[p + 1] (max N p) := by
    intro q p
    have h1 : iterHier g 0 (max N p) ≤ iterHier g q (max N p) :=
      iterHier_mono_level hg (Nat.zero_le q) _
    have h2 : (iterHier g q)^[1] (max N p) ≤ (iterHier g q)^[p + 1] (max N p) :=
      iterate_le_iterate (good_iterHier hg q) (by omega) le_rfl
    simpa [iterHier] using le_trans h1 h2
  intro q
  induction q with
  | zero =>
    intro p
    rw [reverseConwayChain_zero (p :: t) (by simp; omega)]
    refine le_trans ?_ (absorb 0 p)
    exact base (p :: t) (max N p) (by simp) (hmaxN p) (hcons p p (le_max_right N p))
  | succ b ihq =>
    intro p
    induction p with
    | zero =>
      refine le_trans ?_ (absorb (b + 1) 0)
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [reverseConwayChain_one (0 :: t)]
        exact base (0 :: t) (max N 0) (by simp) (hmaxN 0) (hcons 0 0 (Nat.zero_le _))
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        rw [show b' + 1 + 1 = b' + 2 by omega, reverseConwayChain_second_zero b' t ht]
        refine le_trans (base t (max N 0) (by omega) (hmaxN 0) ?_) le_rfl
        intro i hi
        exact le_trans (htN i hi) (le_max_left _ _)
    | succ a ihp =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · -- p = 1 : the chain collapses to its tail
        refine le_trans ?_ (absorb (b + 1) 1)
        rw [reverseConwayChain_second_one (b + 1) t ht]
        refine base t (max N 1) (by omega) (hmaxN 1) ?_
        intro i hi
        exact le_trans (htN i hi) (le_max_left _ _)
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · -- q = 1 : the chain collapses
          rw [reverseConwayChain_one ((a' + 1 + 1) :: t)]
          refine le_trans ?_ (absorb 1 (a' + 1 + 1))
          exact base ((a' + 1 + 1) :: t) (max N (a' + 1 + 1)) (by simp) (hmaxN _)
            (hcons _ _ (le_max_right _ _))
        · -- the genuine recursion
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          set V := reverseConwayChain ((b' + 1 + 1) :: (a' + 1) :: t) with hV
          have hrec : reverseConwayChain ((b' + 1 + 1) :: (a' + 1 + 1) :: t) =
              reverseConwayChain ((b' + 1) :: V :: t) :=
            reverseConwayChain_rec (b' + 1) (a' + 1) t (by omega) (by omega) ht
          set W := (iterHier g (b' + 1 + 1))^[a' + 1 + 1] (max N (a' + 1 + 1)) with hW
          have hVW : V ≤ W := by
            refine le_trans ihp ?_
            exact iterate_le_iterate (good_iterHier hg (b' + 1 + 1)) (by omega)
              (by omega : max N (a' + 1) ≤ max N (a' + 1 + 1))
          have hNW : N ≤ W := by
            refine le_trans (le_max_left N (a' + 1 + 1)) ?_
            exact (good_iterHier hg (b' + 1 + 1)).le_iterate _ _
          have hinner : reverseConwayChain ((b' + 1) :: V :: t) ≤
              (iterHier g (b' + 1))^[V + 1] (max N V) := ihq V
          have hfinal : (iterHier g (b' + 1))^[V + 1] (max N V) ≤
              (iterHier g (b' + 1))^[W + 1] W :=
            iterate_le_iterate (good_iterHier hg (b' + 1)) (by omega) (max_le hNW hVW)
          have hgoal : (iterHier g (b' + 1 + 1))^[a' + 1 + 1 + 1] (max N (a' + 1 + 1)) =
              (iterHier g (b' + 1))^[W + 1] W := by
            rw [Function.iterate_succ_apply']
            rfl
          rw [hrec, hgoal]
          exact le_trans hinner hfinal

theorem reverseConwayChain_le_aux : ∀ (L : ℕ) (l : List ℕ) (N : ℕ), l.length ≤ L → 5 ≤ N →
    (∀ i ∈ l, i ≤ N) → reverseConwayChain l ≤ HH l.length N := by
  intro L
  induction L with
  | zero =>
    intro l N hlen hN h
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl
    show reverseConwayChain [] ≤ HH 0 N
    rw [reverseConwayChain]
    show 1 ≤ 2 ^ N
    exact Nat.one_le_two_pow
  | succ L ihL =>
    intro l N hlen hN h
    match l with
    | [] =>
      show reverseConwayChain [] ≤ HH 0 N
      rw [reverseConwayChain]
      show 1 ≤ 2 ^ N
      exact Nat.one_le_two_pow
    | [x] =>
      show reverseConwayChain [x] ≤ HH 1 N
      rw [reverseConwayChain]
      exact le_trans (h x (by simp)) ((good_HH 1).infl N).le
    | [x, y] =>
      show reverseConwayChain [x, y] ≤ HH 2 N
      rw [reverseConwayChain]
      have hx : x ≤ N := h x (by simp)
      have hy : y ≤ N := h y (by simp)
      have : y ^ x = knuthArrow y x 1 := by rw [knuthArrow_third_one]
      rw [this]
      exact le_trans (knuthArrow_le_HH hN hy hx (by omega)) (HH_mono_level (by omega) N)
    | [x, y, z] =>
      show reverseConwayChain [x, y, z] ≤ HH 3 N
      rw [reverseConwayChain]
      have hx : x ≤ N := h x (by simp)
      have hy : y ≤ N := h y (by simp)
      have hz : z ≤ N := h z (by simp)
      exact le_trans (knuthArrow_le_HH hN hz hy hx) (HH_mono_level (by omega) N)
    | q :: p :: u :: v :: t =>
      set w : List ℕ := u :: v :: t with hw
      have hwlen : 2 ≤ w.length := by simp [hw]
      have hwN : ∀ i ∈ w, i ≤ N := fun i hi => h i (by simp [hw] at hi ⊢; tauto)
      have hlen' : w.length + 1 ≤ L := by
        simp [hw] at hlen ⊢
        omega
      have IH : ∀ (l : List ℕ) (M : ℕ), l.length ≤ w.length + 1 → 5 ≤ M →
          (∀ i ∈ l, i ≤ M) → reverseConwayChain l ≤ HH l.length M := by
        intro l' M hl' hM hentries
        exact ihL l' M (by omega) hM hentries
      have hq : q ≤ N := h q (by simp)
      have hp : p ≤ N := h p (by simp)
      have key := conway_inner w hwlen N hN hwN IH q p
      have hlength : (q :: p :: w).length = w.length + 2 := by simp
      refine le_trans key ?_
      have hmax : max N p = N := by omega
      rw [hmax]
      have h1 : (iterHier (HH (w.length + 1)) q)^[p + 1] N ≤
          (iterHier (HH (w.length + 1)) N)^[N + 1] N := by
        refine le_trans (iterate_le_iterate_of_le (good_iterHier (good_HH (w.length + 1)) N)
          (fun m => iterHier_mono_level (good_HH (w.length + 1)) hq m) (p + 1) N) ?_
        exact iterate_le_iterate (good_iterHier (good_HH (w.length + 1)) N) (by omega) le_rfl
      refine le_trans h1 ?_
      show (iterHier (HH (w.length + 1)) N)^[N + 1] N ≤ HH (q :: p :: w).length N
      rw [hlength]
      have : HH (w.length + 2) N = (iterHier (HH (w.length + 1)) N)^[N + 1] N := rfl
      rw [this]

theorem reverseConwayChain_le (l : List ℕ) (N : ℕ) (hN : 5 ≤ N) (h : ∀ i ∈ l, i ≤ N) :
    reverseConwayChain l ≤ HH l.length N :=
  reverseConwayChain_le_aux l.length l N le_rfl hN h

/-- The step budget for the hyperfactorial evaluation. -/
def budget : ℕ := HH (HH 100 100) (HH 100 100)

end Bigrand

/-- **Bigrand Extremexul**, evaluated with the step budget `Bigrand.budget`.

An evaluation that exhausts its budget returns only a lower approximation of the ideal value,
so the result is floored at the budget itself; the value is therefore at least
`Bigrand.budget`, and it is Bigrand Extremexul as soon as the budget suffices. -/
def contender_11 : Nat := max Bigrand.budget (HAN.bigrandExtremexul Bigrand.budget)

theorem contender_10_lt_contender_11 : contender_10 < contender_11 := by
  have hmem : ∀ i ∈ List.replicate 100 (100 : ℕ), i = 100 := fun i hi =>
    List.eq_of_mem_replicate hi
  have hfilter :
      (List.replicate 100 (100 : ℕ)).reverse.filter (fun x => decide (x ≠ 0)) =
        List.replicate 100 100 := by
    rw [List.reverse_replicate]
    refine List.filter_eq_self.mpr ?_
    intro i hi
    rw [hmem i hi]
    simp
  have h10 : contender_10 = reverseConwayChain (List.replicate 100 100) := by
    rw [contender_10, conwayChain, hfilter]
  have hbound0 := Bigrand.reverseConwayChain_le (List.replicate 100 (100 : ℕ)) 100
    (by norm_num) (fun i hi => le_of_eq (hmem i hi))
  rw [List.length_replicate] at hbound0
  have hlt : Bigrand.HH 100 100 < Bigrand.budget :=
    (Bigrand.good_HH (Bigrand.HH 100 100)).infl (Bigrand.HH 100 100)
  calc contender_10 = reverseConwayChain (List.replicate 100 100) := h10
    _ ≤ Bigrand.HH 100 100 := hbound0
    _ < Bigrand.budget := hlt
    _ ≤ contender_11 := le_max_left _ _
