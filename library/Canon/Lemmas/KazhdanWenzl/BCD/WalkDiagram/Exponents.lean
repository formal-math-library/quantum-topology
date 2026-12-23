/-
Eigenvalues as contents of integers.
-/
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Rule
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The nodes as contents of integers

When `q ^ 2 ≠ 1` and `r ^ 2` is the power `q ^ (2 n)`, the step back along a box of content `c`
has the eigenvalue of the content `-n - c`, so all nodes are contents of integers, and two of
them agree exactly when the integers agree modulo the order of `q ^ 2`.

* `TubaWenzl.Param.conj_content`, `TubaWenzl.Param.eq_of_content_eq`: these facts.
* `TubaWenzl.Param.gain_eq_zero_of_num`: a way in which the gain of a step vanishes.
-/

namespace TubaWenzl

open Finset

universe u

/-- A row has at most `j` boxes exactly when the column `j` has at most `i`. -/
theorem rowLen_le_iff {μ : YoungDiagram} {i j : ℕ} : μ.rowLen i ≤ j ↔ μ.colLen j ≤ i := by
  rw [← not_lt, ← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_iff_lt_colLen]

/-- Adding a box to a row lengthens only the column in which it lands. -/
theorem colLen_addRow {μ : YoungDiagram} {i : ℕ} (h : i ∈ addRows μ) (j : ℕ) :
    (addRow μ i).colLen j = if j = μ.rowLen i then i + 1 else μ.colLen j := by
  refine eq_of_forall_lt_iff fun a => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_addRow h]
  have h1 := mem_addRows.1 h
  have h2 : a < μ.colLen j ↔ j < μ.rowLen a := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  rcases lt_trichotomy a i with ha | rfl | ha
  · have := μ.rowLen_anti a (i - 1) (by omega)
    split_ifs <;> omega
  · split_ifs <;> omega
  · have := μ.rowLen_anti i a ha.le
    split_ifs <;> omega

namespace Param

variable {k : Type u} [Field k] {P : Param k}

/-- The parameter `q - q⁻¹` is not zero when `q ^ 2` has order at least two. -/
theorem eta_ne_zero {l : ℕ} (hl : 2 ≤ l) (hq : IsPrimitiveRoot ((P.q : k) ^ 2) l) :
    P.eta ≠ 0 := fun e => by
  refine hq.ne_one hl ?_
  have := mul_inv_cancel₀ P.q.ne_zero
  rw [eta] at e
  linear_combination (P.q : k) * e + this

/-- Equally scaled values are equal when `q - q⁻¹` is not zero. -/
theorem content_eq_of_scale_eq (hη : P.eta ≠ 0) {a b : k} (h : P.scale a = P.scale b) : a = b :=
  mul_left_cancel₀ hη (add_left_cancel h)

/-- Contents with the same eigenvalue agree modulo the order of `q ^ 2`. -/
theorem dvd_of_content_eq {l : ℕ} (hq : IsPrimitiveRoot ((P.q : k) ^ 2) l) {a b : ℤ}
    (h : P.content a = P.content b) : (l : ℤ) ∣ a - b := by
  have e := congrArg P.scale h
  rw [P.scale_content, P.scale_content] at e
  rw [← hq.zpow_eq_one_iff_dvd, ← zpow_natCast (P.q : k) 2, ← zpow_mul, Nat.cast_ofNat,
    mul_sub, zpow_sub₀ P.q.ne_zero, e, div_self (zpow_ne_zero _ P.q.ne_zero)]

/-- Contents at distance less than the order of `q ^ 2` with the same eigenvalue agree. -/
theorem eq_of_content_eq {l : ℕ} (hq : IsPrimitiveRoot ((P.q : k) ^ 2) l) {a b : ℤ}
    (h : P.content a = P.content b) (hab : |a - b| < l) : a = b :=
  sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (dvd_of_content_eq hq h) hab)

/-- The step back along a content is a content. -/
theorem conj_content (hη : P.eta ≠ 0) {n : ℤ}
    (hr : (P.r : k) ^ 2 = (P.q : k) ^ (2 * n)) (c : ℤ) :
    P.conj (P.content c) = P.content (-n - c) := by
  refine content_eq_of_scale_eq hη ?_
  rw [P.scale_conj (P.scale_content_ne_zero c), P.scale_content, P.scale_content, inv_pow, hr,
    ← zpow_neg, ← zpow_sub₀ P.q.ne_zero]
  congr 1
  ring

/-- A node of a diagram as a content. -/
theorem node_eq_content (hη : P.eta ≠ 0) {n : ℤ}
    (hr : (P.r : k) ^ 2 = (P.q : k) ^ (2 * n)) (μ : YoungDiagram) (s : ℕ ⊕ ℕ) :
    P.node μ s =
      P.content (Sum.elim (fun i => addContent μ i) (fun i => -n - remContent μ i) s) := by
  rcases s with i | i
  · rfl
  · exact conj_content hη hr _

/-- The gain of a step with a node of its own vanishes with its numerator. -/
theorem gain_eq_zero_of_num (hη : P.eta ≠ 0) {μ : YoungDiagram} {i : ℕ}
    (hinj : Set.InjOn (P.node μ) (steps μ)) (hi : i ∈ addRows μ)
    (h : (P.r : k) * P.scale (P.content (addContent μ i)) + P.q = 0 ∨
      P.scale (P.content (addContent μ i)) - (P.q : k)⁻¹ * (P.r : k)⁻¹ = 0) :
    P.stepGain μ (Sum.inl i) = 0 :=
  stepGain_eq_zero_of_num (fun _ hj e => hinj hj (inl_mem_steps.2 hi) e)
    ((mul_eq_zero.1 ((P.num_mul_eta _).trans (mul_eq_zero.2 h))).resolve_right hη)

end Param

end TubaWenzl
