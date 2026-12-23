/-
The conditions on a trajectory which say that a winding function is an integer at time zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConditionMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Condition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Function

/-!
# Integral values of winding functions as conditions

A winding function is a function to the circle on the classes of pairs.  Its integral values at time
zero are given by conditions on monopoles with one more parameter `r`: the sine of the angle and
`r + 1` minus its cosine vanish and `r` is near zero.  Indeed `r` is `0` at the integral values and
`-2` at the values halfway between them.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.windingCondition f`: these conditions.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.windingCondition_eq_zero_iff`: their meaning.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.isCondition_sub`: translations of the values as
  parameters.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.isCondition`: one function.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The conditions with the further parameter `l.2` which say that `f` is an integer at time
zero. -/
def windingCondition (f : MonopoleFloer.Field D.Slice → ℝ) (l : Unit × ℝ)
    (v : ℝ × D.Slice → PairSpace) : ℝ × ℝ :=
  (Real.sin (2 * π * f (D.neck.slice v 0)), l.2 + 1 - Real.cos (2 * π * f (D.neck.slice v 0)))

variable {f : MonopoleFloer.Field D.Slice → ℝ} {l : Unit × ℝ} {v : ℝ × D.Slice → PairSpace}

/-- **Parameters near zero** give the integral values. -/
theorem windingCondition_eq_zero_iff (hl : -2 < l.2) :
    windingCondition f l v = 0 ↔ l = ((), 0) ∧ ∃ m : ℤ, f (D.neck.slice v 0) = m := by
  set t := f (D.neck.slice v 0)
  have hπ : 2 * π ≠ 0 := by positivity
  have h0 (m : ℤ) : 2 * π * t = m * (2 * π) ↔ t = m := by
    rw [mul_comm (m : ℝ), mul_right_inj' hπ]
  refine Prod.ext_iff.trans ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
  · have h3 : Real.cos (2 * π * t) = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with h | h
      · exact h
      · have h4 : l.2 + 1 - Real.cos (2 * π * t) = 0 := h2
        linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h3
    have h4 : l.2 + 1 - Real.cos (2 * π * t) = 0 := h2
    rw [h3, add_sub_cancel_right] at h4
    exact ⟨Prod.ext rfl h4, m, (h0 m).1 hm.symm⟩
  · rintro ⟨rfl, m, hm⟩
    have h1 := (h0 m).2 hm
    constructor
    · change Real.sin (2 * π * t) = 0
      rw [h1]
      exact (Real.sin_int_mul_pi (m * 2)).symm ▸ by push_cast; ring_nf
    · change 0 + 1 - Real.cos (2 * π * t) = 0
      rw [(Real.cos_eq_one_iff _).2 ⟨m, h1.symm⟩]
      norm_num

/-- **The sine of the angle** is a condition. -/
theorem IsWinding.isCondition_sin (hf : D.IsWinding f) (Λ : Type*) [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] : D.spinc.theory.IsCondition fun (_ : Λ) v =>
      Real.sin (2 * π * f (D.neck.slice v 0)) :=
  isCondition_apply (hf.comp (φ := fun t => Real.sin (2 * π * t))
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) fun t => by
      simp only [mul_add, mul_one, Real.sin_add_two_pi]) Λ

/-- The cosine of the angle is a condition. -/
private theorem IsWinding.isCondition_cos (hf : D.IsWinding f) (Λ : Type*) [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] : D.spinc.theory.IsCondition fun (_ : Λ) v =>
      Real.cos (2 * π * f (D.neck.slice v 0)) :=
  isCondition_apply (hf.comp (φ := fun t => Real.cos (2 * π * t))
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) fun t => by
      simp only [mul_add, mul_one, Real.cos_add_two_pi]) Λ

/-- **Translations of the values** as further parameters. -/
theorem IsWinding.isCondition_sub (hf : D.IsWinding f) :
    D.spinc.theory.IsCondition fun l : (Unit × ℝ) × ℝ =>
      windingCondition (fun x => f x - l.2) l.1 := by
  have h := ((hf.isCondition_sin ((Unit × ℝ) × ℝ)).prodMk (hf.isCondition_cos _)).comp
    (f := fun q : ((Unit × ℝ) × ℝ) × ℝ × ℝ =>
      (q.2.1 * Real.cos (2 * π * q.1.2) - q.2.2 * Real.sin (2 * π * q.1.2),
        q.1.1.2 + 1 - (q.2.2 * Real.cos (2 * π * q.1.2) + q.2.1 * Real.sin (2 * π * q.1.2))))
    (by fun_prop)
  convert h using 3 with l v
  rw [windingCondition, mul_sub, Real.sin_sub, Real.cos_sub]

/-- **The integral values at time zero** are a condition. -/
theorem IsWinding.isCondition (hf : D.IsWinding f) :
    D.spinc.theory.IsCondition (windingCondition f) := by
  simpa using hf.isCondition_sub.precomp (f := fun l : Unit × ℝ => (l, (0 : ℝ))) (by fun_prop)

end FurtherProofs.MonopoleKnot.SliceDatum
