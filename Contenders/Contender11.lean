/-
Copyright (c) 2026 yugt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yugt
-/
import Contenders.Contender10
import Mathlib.SetTheory.Ordinal.Notation

/-!
# The fast-growing hierarchy at `ε₀`

Contender 11 is `f_{ε₀}(100)`, using Mathlib's computable ordinal notations below `ε₀`
(`ONote`) and their fast-growing hierarchy `ONote.fastGrowing`, with Mathlib's
fundamental sequences.

To beat the Conway chain `100 → 100 → ⋯ → 100` of length `100` (contender 10) we show:

* `f_α(n)` is inflationary, and descending along fundamental sequences at argument `n`
  (the relation `Desc n`) can only decrease `f_·(n)`;
* Knuth arrows sit below the finite levels: `a ↑^k x ≤ f_{k+2}(x)` for `x ≥ a ≥ 2`;
* every level `ω·(j+1) + k` is monotone in its argument and satisfies `2y + 100 ≤ f(y)`
  for `y ≥ 100`, which absorbs the affine shifts below;
* Felix Pernegger's `conwayHierarchy` over a base bounded by `f_β` is bounded level by
  level by `f_{β+k}` (`hier_bound`); by induction on the length, the chain
  `100 → ⋯ → 100 → x` with `j + 2` hundreds is at most `f_{ω·(j+1)}(2x + 100)` (`phi_le`);
* at argument `100`, the fundamental sequences lead from `ε₀` down through `ω^ω` and `ω²`
  to `ω·101`, which lies above every level used.

No previous contender is used in the definition.
-/

open ONote

namespace FastGrowingChain

/-- Iterating an inflationary function from `n ≥ 1` never goes below `n`. -/
theorem le_iterate {g : ℕ → ℕ} (hg : ∀ x, 1 ≤ x → x < g x) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k, n ≤ g^[k] n
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := le_iterate hg hn k
    exact le_of_lt (lt_of_le_of_lt ih (hg _ (le_trans hn ih)))

/-- After at least one step, iterating an inflationary function stays above one step. -/
theorem iterate_ge_one_step {g : ℕ → ℕ} (hg : ∀ x, 1 ≤ x → x < g x) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k, g n ≤ g^[k + 1] n
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iterate_ge_one_step hg hn k
    have hpos : 1 ≤ g^[k + 1] n := le_trans hn (le_iterate hg hn (k + 1))
    exact le_of_lt (lt_of_le_of_lt ih (hg _ hpos))

/-- (A) Every level of the fast-growing hierarchy is inflationary from `1` on. -/
theorem lt_fastGrowing (o : ONote) : ∀ n : ℕ, 1 ≤ n → n < fastGrowing o n := by
  refine (InvImage.wf ONote.repr wellFounded_lt).induction
    (C := fun o => ∀ n : ℕ, 1 ≤ n → n < fastGrowing o n) o ?_
  intro o ih n hn
  have hp := fundamentalSequence_has_prop o
  rcases h : fundamentalSequence o with (_ | a) | f
  · rw [fastGrowing_zero' o h]
    exact Nat.lt_succ_self n
  · rw [h] at hp
    have hlt : a.repr < o.repr := by
      rw [hp.1]
      exact Order.lt_succ _
    rw [fastGrowing_succ o h]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := iterate_ge_one_step (fun x hx => ih a hlt x hx) hn k
    exact lt_of_lt_of_le (ih a hlt _ hn) h1
  · rw [h] at hp
    rw [fastGrowing_limit o h]
    exact ih (f _) (lt_def.mp (hp.2.1 _).2.1) _ hn

/-- `Desc n β α`: starting from `α` and, with the parameter `n` fixed, repeatedly replacing a
limit by its `n`-th fundamental-sequence term or a successor by its predecessor, one reaches `β`. -/
inductive Desc (n : ℕ) : ONote → ONote → Prop
  | refl (α : ONote) : Desc n α α
  | limit {α β : ONote} {f : ℕ → ONote} (h : fundamentalSequence α = Sum.inr f) :
      Desc n β (f n) → Desc n β α
  | succ {α β a : ONote} (h : fundamentalSequence α = Sum.inl (some a)) :
      Desc n β a → Desc n β α

/-- (B) Along such a descent the value at the fixed parameter can only drop. -/
theorem fastGrowing_le_of_desc {n : ℕ} (hn : 1 ≤ n) {β α : ONote} (hd : Desc n β α) :
    fastGrowing β n ≤ fastGrowing α n := by
  induction hd with
  | refl => exact le_rfl
  | limit h _ ih => rw [fastGrowing_limit _ h]; exact ih
  | @succ α' β' a h _ ih =>
    rw [fastGrowing_succ _ h]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact le_trans ih (iterate_ge_one_step (fun x hx => lt_fastGrowing a x hx) hn k)

theorem Desc.trans {n : ℕ} {γ β α : ONote} (h₁ : Desc n γ β) (h₂ : Desc n β α) :
    Desc n γ α := by
  induction h₂ with
  | refl => exact h₁
  | limit h _ ih => exact .limit h (ih h₁)
  | succ h _ ih => exact .succ h (ih h₁)

/-- (L4) Every notation descends to `0`. -/
theorem desc_zero (n : ℕ) (o : ONote) : Desc n 0 o := by
  refine (InvImage.wf ONote.repr wellFounded_lt).induction (C := fun o => Desc n 0 o) o ?_
  intro o ih
  have hp := fundamentalSequence_has_prop o
  rcases h : fundamentalSequence o with (_ | a) | f
  · rw [h] at hp
    rw [show o = 0 from hp]
    exact .refl 0
  · rw [h] at hp
    exact .succ h (ih a (show a.repr < o.repr by rw [hp.1]; exact Order.lt_succ _))
  · rw [h] at hp
    exact .limit h (ih (f n) (lt_def.mp (hp.2.1 n).2.1))

/-- (L1) The tail of `ω ^ e * m + α` descends on its own. -/
theorem desc_tail {n : ℕ} (e : ONote) (m : ℕ+) {β α : ONote} (hd : Desc n β α) :
    Desc n (oadd e m β) (oadd e m α) := by
  induction hd with
  | refl => exact .refl _
  | @limit α β f h _ ih =>
    exact .limit (f := fun i => oadd e m (f i)) (by simp [fundamentalSequence, h]) ih
  | @succ α β a h _ ih =>
    exact .succ (a := oadd e m a) (by simp [fundamentalSequence, h]) ih

/-- (L3) The leading coefficient descends by one. -/
theorem desc_coeff (n : ℕ) (e : ONote) (k : ℕ) :
    Desc n (oadd e k.succPNat 0) (oadd e (k + 1).succPNat 0) := by
  rcases he : fundamentalSequence e with (_ | e') | f
  · refine .succ (a := oadd 0 k.succPNat 0) ?_ ?_
    · have : e = 0 := by
        have := fundamentalSequence_has_prop e; rw [he] at this; exact this
      subst this
      simp [fundamentalSequence]
    · have : e = 0 := by
        have := fundamentalSequence_has_prop e; rw [he] at this; exact this
      subst this; exact .refl _
  · refine .limit (f := fun i => oadd e k.succPNat (oadd e' i.succPNat 0)) ?_ ?_
    · simp [fundamentalSequence, he]
    · exact desc_tail e _ (desc_zero n _)
  · refine .limit (f := fun i => oadd e k.succPNat (oadd (f i) 1 0)) ?_ ?_
    · simp [fundamentalSequence, he]
    · exact desc_tail e _ (desc_zero n _)

/-- (L2) The exponent of `ω ^ e` descends. -/
theorem desc_coeff_one (n : ℕ) (e : ONote) : ∀ k : ℕ, Desc n (oadd e 1 0) (oadd e k.succPNat 0)
  | 0 => .refl _
  | k + 1 => (desc_coeff_one n e k).trans (desc_coeff n e k)

theorem desc_exp {n : ℕ} {e' e : ONote} (hd : Desc n e' e) :
    Desc n (oadd e' 1 0) (oadd e 1 0) := by
  induction hd with
  | refl => exact .refl _
  | @limit α β f h _ ih =>
    exact .limit (f := fun i => oadd (f i) 1 0) (by rw [fundamentalSequence, h]; rfl) ih
  | @succ α β a h _ ih =>
    refine .limit (f := fun i => oadd a i.succPNat 0) (by rw [fundamentalSequence, h]; rfl) ?_
    exact ih.trans (desc_coeff_one n a n)

/-- The tower `ω ↑↑ i` used by `fastGrowingε₀`. -/
def tower (i : ℕ) : ONote := (fun a => a.oadd 1 0)^[i] 0

theorem tower_succ (i : ℕ) : tower (i + 1) = oadd (tower i) 1 0 :=
  Function.iterate_succ_apply' _ _ _


/-! ## Generic iteration lemmas -/

theorem iterate_count_mono {g : ℕ → ℕ} (hg : ∀ x, 1 ≤ x → x < g x) {n : ℕ} (hn : 1 ≤ n)
    {j k : ℕ} (hjk : j ≤ k) : g^[j] n ≤ g^[k] n := by
  induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.of_le_succ hjk with h | h
    · rw [Function.iterate_succ_apply']
      have h1 := ih h
      have hpos : 1 ≤ g^[k] n := le_trans hn (le_iterate hg hn k)
      exact le_trans h1 (le_of_lt (hg _ hpos))
    · rw [h]

/-- If a monotone, inflationary `g` is bounded by `F` from `a` on, so are its iterates. -/
theorem iterate_le_of_le {g F : ℕ → ℕ} (hg : Monotone g) (hinfl : ∀ y, y ≤ g y) {a : ℕ}
    (hgF : ∀ y, a ≤ y → g y ≤ F y) {x : ℕ} (hx : a ≤ x) :
    ∀ k, g^[k] x ≤ F^[k] x ∧ a ≤ g^[k] x
  | 0 => ⟨le_rfl, hx⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := iterate_le_of_le hg hinfl hgF hx k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨le_trans (hg h1) (hgF _ (le_trans h2 h1)), le_trans h2 (hinfl _)⟩

/-! ## Finite levels and their descents -/

theorem fs_ofNat_succ (k : ℕ) : fundamentalSequence (ofNat (k + 1)) = Sum.inl (some (ofNat k)) := by
  cases k <;> rfl

theorem fs_oadd_of_succ (e : ONote) (m : ℕ+) {b b' : ONote}
    (h : fundamentalSequence b = Sum.inl (some b')) :
    fundamentalSequence (oadd e m b) = Sum.inl (some (oadd e m b')) := by
  simp [fundamentalSequence, h]

theorem fg_ofNat_succ (k x : ℕ) :
    fastGrowing (ofNat (k + 1)) x = (fastGrowing (ofNat k))^[x] x := by
  rw [fastGrowing_succ _ (fs_ofNat_succ k)]

theorem fg_two (x : ℕ) : fastGrowing (ofNat 2) x = 2 ^ x * x := congrFun fastGrowing_two x

theorem desc_ofNat_le (n : ℕ) {j k : ℕ} (h : j ≤ k) : Desc n (ofNat j) (ofNat k) := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact .refl _
  | succ k ih =>
    rcases Nat.of_le_succ h with h | h
    · exact .succ (fs_ofNat_succ k) (ih h)
    · rw [h]; exact .refl _

/-- Every level `f_k` and `f_{ω+k}` is monotone in the argument. -/
theorem mono_ofNat : ∀ k, Monotone (fastGrowing (ofNat k))
  | 0 => by
    intro x y h
    show fastGrowing 0 x ≤ fastGrowing 0 y
    rw [fastGrowing_zero]; exact Nat.succ_le_succ h
  | k + 1 => by
    intro x y h
    rw [fg_ofNat_succ, fg_ofNat_succ]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · exact le_trans (Monotone.iterate (mono_ofNat k) x h)
        (iterate_count_mono (fun z hz => lt_fastGrowing _ z hz) (le_trans hx h) h)

/-! ## Knuth arrows below the finite levels -/

theorem knuthArrow_succ_eq_iterate (a b n : ℕ) :
    knuthArrow a b (n + 1) = (fun y => knuthArrow a y n)^[b] 1 := by
  induction b with
  | zero => rw [knuthArrow_zero_succ]; rfl
  | succ b ih => rw [knuthArrow_succ_succ, ih, Function.iterate_succ_apply']

/-- `a ↑^k x ≤ f_{k+2}(x)` once `x ≥ a ≥ 2`. -/
theorem knuthArrow_le_fg {a : ℕ} (ha : 2 ≤ a) :
    ∀ k x, a ≤ x → knuthArrow a x k ≤ fastGrowing (ofNat (k + 2)) x
  | 0, x, hx => by
    rw [knuthArrow_third_zero, fg_two]
    exact Nat.mul_le_mul_right x (le_trans hx (Nat.lt_two_pow_self).le)
  | k + 1, x, hx => by
    rw [knuthArrow_succ_eq_iterate, fg_ofNat_succ]
    have hmono : Monotone fun y => knuthArrow a y k :=
      fun _ _ h => knuthArrow_mono_second a k (by omega) h
    have hinfl : ∀ y, y ≤ knuthArrow a y k :=
      StrictMono.id_le fun _ _ h => knuthArrow_lt_second a k ha h
    calc (fun y => knuthArrow a y k)^[x] 1 ≤ (fun y => knuthArrow a y k)^[x] x :=
          Monotone.iterate hmono x (by omega)
      _ ≤ (fastGrowing (ofNat (k + 2)))^[x] x :=
          (iterate_le_of_le hmono hinfl (fun y hy => knuthArrow_le_fg ha k y hy) hx x).1


/-! ## Descending along `ε₀[n]` -/

theorem desc_coeff_le (n : ℕ) (e : ONote) {j k : ℕ} (h : j ≤ k) :
    Desc n (oadd e j.succPNat 0) (oadd e k.succPNat 0) := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact .refl _
  | succ k ih =>
    rcases Nat.of_le_succ h with h | h
    · exact (ih h).trans (desc_coeff n e k)
    · rw [h]; exact .refl _

theorem desc_tower (n : ℕ) : ∀ i k, Desc n (tower i) (tower (i + k))
  | 0, k => desc_zero n _
  | i + 1, k => by
    rw [Nat.add_right_comm, tower_succ, tower_succ]
    exact desc_exp (desc_tower n i k)

theorem fs_tower_three :
    fundamentalSequence (tower 3) = Sum.inr fun i => oadd (ofNat (i + 1)) 1 0 := rfl

theorem fs_omega_sq :
    fundamentalSequence (oadd (ofNat 2) 1 0) = Sum.inr fun i => oadd (ofNat 1) i.succPNat 0 := rfl


/-! ## The levels `ω·(j+1) + k` -/

/-- `ω·(j+1) + k`. -/
def omegaMul (j k : ℕ) : ONote := oadd (ofNat 1) j.succPNat (ofNat k)

theorem fs_omegaMul_succ (j k : ℕ) :
    fundamentalSequence (omegaMul j (k + 1)) = Sum.inl (some (omegaMul j k)) :=
  fs_oadd_of_succ _ _ (fs_ofNat_succ k)

theorem fs_omegaMul_limit (j : ℕ) :
    fundamentalSequence (omegaMul (j + 1) 0) = Sum.inr fun i => omegaMul j (i + 1) := rfl

theorem fs_omegaMul_zero :
    fundamentalSequence (omegaMul 0 0) = Sum.inr fun i => ofNat (i + 1) := rfl

theorem fg_succ_apply {α a : ONote} (h : fundamentalSequence α = Sum.inl (some a)) (x : ℕ) :
    fastGrowing α x = (fastGrowing a)^[x] x := by
  rw [fastGrowing_succ _ h]

theorem fg_limit_apply {α : ONote} {g : ℕ → ONote} (h : fundamentalSequence α = Sum.inr g)
    (x : ℕ) : fastGrowing α x = fastGrowing (g x) x := by
  rw [fastGrowing_limit _ h]

theorem desc_omegaMul_le (y j : ℕ) {a b : ℕ} (h : a ≤ b) :
    Desc y (omegaMul j a) (omegaMul j b) := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact .refl _
  | succ b ih =>
    rcases Nat.of_le_succ h with h | h
    · exact .succ (fs_omegaMul_succ j b) (ih h)
    · rw [h]; exact .refl _

theorem desc_omegaMul_lt (y : ℕ) {j a : ℕ} (ha : a ≤ y + 1) :
    ∀ {j'}, j < j' → Desc y (omegaMul j a) (omegaMul j' 0)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j' + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (desc_omegaMul_lt y ha h).trans
        (.limit (fs_omegaMul_limit j') (desc_omegaMul_le y j' (Nat.zero_le _)))
    · exact .limit (fs_omegaMul_limit j) (desc_omegaMul_le y j ha)

theorem desc_omegaMul_lt' {y j a j' b : ℕ} (ha : a ≤ y + 1) (hj : j < j') :
    Desc y (omegaMul j a) (omegaMul j' b) :=
  (desc_omegaMul_lt y ha hj).trans (desc_omegaMul_le y j' (Nat.zero_le b))

theorem desc_ofNat_omegaMul {y m : ℕ} (hm : m ≤ y + 1) (j k : ℕ) :
    Desc y (ofNat m) (omegaMul j k) := by
  have h0 : Desc y (ofNat m) (omegaMul 0 0) := .limit fs_omegaMul_zero (desc_ofNat_le y hm)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact h0.trans (desc_omegaMul_le y 0 (Nat.zero_le k))
  · exact h0.trans (desc_omegaMul_lt' (Nat.zero_le _) hj)

theorem mono_of_succ {α a : ONote} (h : fundamentalSequence α = Sum.inl (some a))
    (hm : Monotone (fastGrowing a)) : Monotone (fastGrowing α) := by
  intro x y hxy
  rw [fg_succ_apply h, fg_succ_apply h]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact le_trans (Monotone.iterate hm x hxy)
      (iterate_count_mono (fun z hz => lt_fastGrowing _ z hz) (le_trans hx hxy) hxy)

theorem mono_of_limit {α : ONote} {g : ℕ → ONote} (h : fundamentalSequence α = Sum.inr g)
    (hm : ∀ i, Monotone (fastGrowing (g i))) (hd : ∀ y i, i ≤ y → Desc y (g i) (g y)) :
    Monotone (fastGrowing α) := by
  intro x y hxy
  rw [fg_limit_apply h, fg_limit_apply h]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [Nat.le_zero.mp hxy]
  · exact le_trans (hm x hxy) (fastGrowing_le_of_desc hy (hd y x hxy))

theorem mono_omegaMul : ∀ j k, Monotone (fastGrowing (omegaMul j k))
  | j, k + 1 => mono_of_succ (fs_omegaMul_succ j k) (mono_omegaMul j k)
  | 0, 0 => mono_of_limit fs_omegaMul_zero (fun i => mono_ofNat _)
      (fun y _ h => desc_ofNat_le y (by omega))
  | j + 1, 0 => mono_of_limit (fs_omegaMul_limit j) (fun i => mono_omegaMul j _)
      (fun y _ h => desc_omegaMul_le y j (by omega))

theorem slack_mul (j k : ℕ) {y : ℕ} (hy : 100 ≤ y) :
    2 * y + 100 ≤ fastGrowing (omegaMul j k) y := by
  have h4 : 4 ≤ 2 ^ y :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ y by omega))
  calc 2 * y + 100 ≤ 2 ^ y * y := by nlinarith
    _ = fastGrowing (ofNat 2) y := (fg_two y).symm
    _ ≤ fastGrowing (omegaMul j k) y :=
        fastGrowing_le_of_desc (by omega) (desc_ofNat_omegaMul (by omega) j k)

/-- `f_β(300) ≤ f_{β+1}(100)` at the levels `β = ω·(j+1) + k`. -/
theorem fg_300_le (j k : ℕ) :
    fastGrowing (omegaMul j k) 300 ≤ fastGrowing (omegaMul j (k + 1)) 100 := by
  set F := fastGrowing (omegaMul j k)
  rw [fg_succ_apply (fs_omegaMul_succ j k)]
  calc F 300 ≤ F (F 100) := mono_omegaMul j k (slack_mul j k le_rfl)
    _ = F^[2] 100 := rfl
    _ ≤ F^[100] 100 :=
        iterate_count_mono (fun z hz => lt_fastGrowing _ z hz) (by norm_num) (by norm_num)

/-! ## An abstract bound for Felix's `conwayHierarchy` -/

theorem hier_bound {f : ℕ → ℕ} {V : ℕ} {F : ℕ → ℕ → ℕ}
    (hmono : ∀ k, Monotone (F k)) (hgrow : ∀ k z, 1 ≤ z → z < F k z)
    (hslack : ∀ k y, 100 ≤ y → 2 * y + 100 ≤ F k y)
    (hsucc : ∀ k y, F (k + 1) y = (F k)^[y] y)
    (hf : ∀ x, f x ≤ F 0 (2 * x + 100)) (hV : ∀ k, V ≤ F k (F k 100)) :
    ∀ k x, conwayHierarchy f V k x ≤ F k (2 * x + 100)
  | 0, x => by simp only [conwayHierarchy]; exact hf x
  | k + 1, 0 => by
    simp only [conwayHierarchy, hsucc]
    calc V ≤ (F k)^[2] 100 := hV k
      _ ≤ (F k)^[2 * 0 + 100] 100 := iterate_count_mono (hgrow k) (by norm_num) (by norm_num)
  | k + 1, n + 1 => by
    simp only [conwayHierarchy]
    set H := conwayHierarchy f V k
    have hFge : ∀ j, 100 ≤ (F k)^[j] 100 := le_iterate (hgrow k) (by norm_num)
    have key : ∀ j, H^[j] V ≤ (F k)^[2 * j + 2] 100 := by
      intro j
      induction j with
      | zero => exact hV k
      | succ j ih =>
        rw [Function.iterate_succ_apply', show 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 by ring,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
        calc H (H^[j] V) ≤ F k (2 * H^[j] V + 100) :=
              hier_bound hmono hgrow hslack hsucc hf hV k _
          _ ≤ F k (2 * (F k)^[2 * j + 2] 100 + 100) := hmono k (by omega)
          _ ≤ F k (F k ((F k)^[2 * j + 2] 100)) := hmono k (hslack k _ (hFge _))
    rw [hsucc]
    calc H^[n] V ≤ (F k)^[2 * n + 2] 100 := key n
      _ ≤ (F k)^[2 * n + 2] (2 * (n + 1) + 100) := Monotone.iterate (hmono k) _ (by omega)
      _ ≤ (F k)^[2 * (n + 1) + 100] (2 * (n + 1) + 100) :=
          iterate_count_mono (hgrow k) (by omega) (by omega)

/-! ## Conway chains of arbitrary length -/

/-- `100 → ⋯ → 100 → n` with `j + 2` hundreds, in Felix's reversed convention. -/
def phi (j n : ℕ) : ℕ := reverseConwayChain (n :: List.replicate (j + 2) 100)

/-- `100 → ⋯ → 100` with `j + 2` hundreds. -/
def Vc (j : ℕ) : ℕ := reverseConwayChain (List.replicate (j + 2) 100)

theorem Vc_eq_phi_one (j : ℕ) : Vc j = phi j 1 := (reverseConwayChain_one _).symm

theorem phi_strongGrowth (j : ℕ) : StrongGrowth (phi j) :=
  reverseConwayChain_strongGrowth _
    (fun i hi => by rw [List.eq_of_mem_replicate hi]; norm_num) (by simp [List.getLast?_replicate])

theorem Vc_ge (j : ℕ) : 3 ≤ Vc j := by
  rw [Vc_eq_phi_one]; have := (phi_strongGrowth j).2 1 le_rfl; omega

theorem phi_succ_eq (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    phi (j + 1) n = conwayHierarchy (phi j) (Vc j) (n - 1) 100 := by
  unfold phi
  rw [show j + 1 + 2 = (j + 2) + 1 by ring, List.replicate_succ]
  exact reverseConwayChain_eq_hierarchy _ (by simp) (phi_strongGrowth j) (Vc_ge j) hn
    (by norm_num)

theorem phi_succ_zero (j : ℕ) : phi (j + 1) 0 = phi j 100 := by
  unfold phi
  rw [reverseConwayChain_zero _ (by simp), show j + 1 + 2 = (j + 2) + 1 by ring,
    List.replicate_succ]

/-- `n ↦ 100 → 100 → n`. -/
theorem phi_zero_eq (n : ℕ) : phi 0 n = knuthArrow 100 100 n := by
  show reverseConwayChain [n, 100, 100] = _
  rw [reverseConwayChain]

theorem phi_zero_le (x : ℕ) : phi 0 x ≤ fastGrowing (omegaMul 0 0) (2 * x + 100) := by
  rw [phi_zero_eq]
  calc knuthArrow 100 100 x ≤ fastGrowing (ofNat (x + 2)) 100 :=
        knuthArrow_le_fg (by norm_num) x 100 le_rfl
    _ ≤ fastGrowing (ofNat (x + 2)) (2 * x + 100) := mono_ofNat _ (by omega)
    _ ≤ fastGrowing (omegaMul 0 0) (2 * x + 100) :=
        fastGrowing_le_of_desc (by omega) (desc_ofNat_omegaMul (by omega) 0 0)

/-- The main estimate: `phi j x ≤ f_{ω·(j+1)}(2x + 100)`. -/
theorem phi_le : ∀ j x, phi j x ≤ fastGrowing (omegaMul j 0) (2 * x + 100) := by
  intro j
  induction j with
  | zero => exact phi_zero_le
  | succ j ih =>
    intro x
    rcases x with _ | n
    · rw [phi_succ_zero]
      calc phi j 100 ≤ fastGrowing (omegaMul j 0) 300 := ih 100
        _ ≤ fastGrowing (omegaMul j 1) 100 := fg_300_le j 0
        _ ≤ fastGrowing (omegaMul (j + 1) 0) (2 * 0 + 100) :=
            fastGrowing_le_of_desc (by norm_num) (desc_omegaMul_lt' (by norm_num) (by omega))
    · rw [phi_succ_eq j (by omega), Nat.add_sub_cancel]
      set F : ℕ → ℕ → ℕ := fun k => fastGrowing (omegaMul j k)
      have hV : ∀ k, Vc j ≤ F k (F k 100) := by
        intro k
        rw [Vc_eq_phi_one]
        calc phi j 1 ≤ fastGrowing (omegaMul j 0) 102 := ih 1
          _ ≤ F k 102 := fastGrowing_le_of_desc (by norm_num)
              (desc_omegaMul_le 102 j (Nat.zero_le k))
          _ ≤ F k (F k 100) := mono_omegaMul j k
              (le_trans (by norm_num : 102 ≤ 2 * 100 + 100) (slack_mul j k le_rfl))
      have hH := hier_bound (F := F) (fun k => mono_omegaMul j k)
        (fun k z hz => lt_fastGrowing _ z hz) (fun k y hy => slack_mul j k hy)
        (fun k y => fg_succ_apply (fs_omegaMul_succ j k) y) ih hV n 100
      calc conwayHierarchy (phi j) (Vc j) n 100 ≤ F n 300 := hH
        _ ≤ F (n + 1) 100 := fg_300_le j n
        _ ≤ F (n + 1) (2 * (n + 1) + 100) := mono_omegaMul j _ (by omega)
        _ ≤ fastGrowing (omegaMul (j + 1) 0) (2 * (n + 1) + 100) :=
            fastGrowing_le_of_desc (by omega) (desc_omegaMul_lt' (by omega) (by omega))

/-! ## Back to `ε₀` -/

theorem desc_omegaMul_tower {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Desc n (omegaMul n 0) (tower (3 + k)) := by
  have h1 : Desc n (oadd (ofNat 2) 1 0) (tower 3) :=
    .limit fs_tower_three (desc_exp (desc_ofNat_le n (by omega)))
  have h2 : Desc n (omegaMul n 0) (oadd (ofNat 2) 1 0) := .limit fs_omega_sq (.refl _)
  exact h2.trans (h1.trans (desc_tower n 3 k))

theorem fg_omegaMul_le_eps {j k : ℕ} (hj : j < 100) (hk : k ≤ 101) :
    fastGrowing (omegaMul j k) 100 ≤ fastGrowingε₀ 100 :=
  fastGrowing_le_of_desc (by norm_num)
    ((desc_omegaMul_lt' hk hj).trans (desc_omegaMul_tower (n := 100) (by norm_num) 97))

theorem conwayChain_replicate_eq :
    conwayChain (List.replicate 100 100) = phi 97 100 := by
  have h : conwayChain (List.replicate 100 100) = reverseConwayChain (List.replicate 100 100) := by
    simp [conwayChain]
  rw [h, show (100 : ℕ) = 99 + 1 from rfl, List.replicate_succ]
  rfl

theorem chain100_lt : conwayChain (List.replicate 100 100) < fastGrowingε₀ 100 := by
  rw [conwayChain_replicate_eq]
  set F := fastGrowing (omegaMul 97 1)
  have hA : 1 ≤ F 100 := le_trans (by norm_num) (lt_fastGrowing _ 100 (by norm_num)).le
  calc phi 97 100 ≤ fastGrowing (omegaMul 97 0) 300 := phi_le 97 100
    _ ≤ F 100 := fg_300_le 97 0
    _ < F (F 100) := lt_fastGrowing _ _ hA
    _ = F^[2] 100 := rfl
    _ ≤ F^[100] 100 :=
        iterate_count_mono (fun z hz => lt_fastGrowing _ z hz) (by norm_num) (by norm_num)
    _ = fastGrowing (omegaMul 97 2) 100 := (fg_succ_apply (fs_omegaMul_succ 97 1) 100).symm
    _ ≤ fastGrowingε₀ 100 := fg_omegaMul_le_eps (by norm_num) (by norm_num)

end FastGrowingChain

/-- Submitted by yugt. -/
def contender_11 : Nat := ONote.fastGrowingε₀ 100

theorem contender_10_lt_contender_11 : contender_10 < contender_11 :=
  FastGrowingChain.chain100_lt
