/-
Walk rules for the fusion parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Galois
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthoSymplectic

/-!
# Walk rules for the parameters of the fusion categories

A parameter pair of a symplectic, or for odd `N` ortho-symplectic, fusion label set in the family
of its column bound makes the label set regular, so there is a walk rule on it, and its steps
from `[1]` to `[2]` and `[1, 1]` have the eigenvalues `q` and `-q⁻¹`.

* `TubaWenzl.isRegular_labelSet_false_false`, `TubaWenzl.isRegular_labelSet_true_false`: the
  regularity.
* `TubaWenzl.Param.IsRegular.val_oneBox_twoRow`, `TubaWenzl.Param.IsRegular.val_oneBox_twoCol`:
  the eigenvalues of the two steps.
-/

namespace TubaWenzl

open Finset

/-- A parameter pair of a symplectic label set in its family makes it regular. -/
theorem isRegular_labelSet_false_false {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (P : Param ℂ)
    (h : IsFusionParameter (labelSet false false N M) (P.q : ℂ) P.r) :
    P.IsRegular (labelSet false false N M) := by
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain rfl : l = 2 * (N + M + 1) := by
    rw [order_eq_exponent_add hl hb hb']
    simp only [exponent]
    omega
  rw [labelSet_false_false]
  refine isRegular_symplecticLabels P hl ?_ hb.2
  have hq := P.q.ne_zero
  have e : (P.q : ℂ) ^ (2 * M + 1) = (P.r : ℂ)⁻¹ := by
    have := hb'.2
    linear_combination this
  rw [show 2 * (N + M + 1) = 2 * N + 1 + (2 * M + 1) by omega, pow_add, e, hb.2]
  field_simp

/-- A parameter pair of an ortho-symplectic label set with `N` odd and `r = q ^ (N - 1)` makes it
regular. -/
theorem isRegular_labelSet_true_false {N M : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hM : 3 ≤ M)
    (P : Param ℂ) (h : IsFusionParameter (labelSet true false N M) (P.q : ℂ) P.r)
    (hr : (P.r : ℂ) = (P.q : ℂ) ^ (N - 1)) :
    P.IsRegular (labelSet true false N M) := by
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain rfl : l = N + 2 * M := by
    rw [order_eq_exponent_add hl hb hb']
    simp only [exponent]
    omega
  rw [labelSet_true_false]
  refine isRegular_orthoSymplecticLabels P hodd (by omega) ?_ hr
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun j hj => hl.dvd_of_pow_eq_one j ?_⟩
  · have hq := P.q.ne_zero
    have e : (P.q : ℂ) ^ (2 * M + 1) = (P.r : ℂ)⁻¹ := by
      have := hb'.2
      linear_combination this
    rw [show N + 2 * M = N - 1 + (2 * M + 1) by omega, pow_add, e, ← hr,
      mul_inv_cancel₀ P.r.ne_zero]
  · rw [← pow_mul, mul_comm, pow_mul, hj, one_pow]

namespace Param.IsRegular

variable {k : Type*} [Field k] {P : Param k} {S : Set YoungDiagram}

/-- The step from one box to a row of two boxes has the eigenvalue `q`. -/
theorem val_oneBox_twoRow (h : P.IsRegular S) (h2 : (2 : k) ≠ 0) (b c : (h.walkRule h2).V)
    (hb : b.1 = oneBox) (hc : c.1 = twoRow) : (h.walkRule h2).val b c = (P.q : k) := by
  show P.stepValue b.1 c.1 = _
  rw [hb, hc, stepValue, if_pos (by decide), show contentSum twoRow - contentSum oneBox = 0 + 1
    by decide, P.content_add_one, P.content_zero, Param.right, mul_zero, add_zero]

/-- The step from one box to a column of two boxes has the eigenvalue `-q⁻¹`. -/
theorem val_oneBox_twoCol (h : P.IsRegular S) (h2 : (2 : k) ≠ 0) (b c : (h.walkRule h2).V)
    (hb : b.1 = oneBox) (hc : c.1 = twoCol) : (h.walkRule h2).val b c = -(P.q : k)⁻¹ := by
  show P.stepValue b.1 c.1 = _
  rw [hb, hc, stepValue, if_pos (by decide), show contentSum twoCol - contentSum oneBox = 0 - 1
    by decide, P.content_sub_one, P.content_zero, Param.below, mul_zero, add_zero]

end Param.IsRegular

end TubaWenzl
