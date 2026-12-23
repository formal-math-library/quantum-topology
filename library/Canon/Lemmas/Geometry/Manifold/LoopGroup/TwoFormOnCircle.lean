/-
A value of the two-form of connections for the circle group.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoFormAtZero
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two-form of connections for the circle group

## Main result

* `LieGroup.IsLoopConnectionForm.apply_zero_const_sin`: at the zero connection a constant and
  `sin (2 π t)` times it are paired to `-1 / (2 π)` times the squared length.
-/

open SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- **A value of the two-form for the circle group**: at the zero connection it pairs a constant
`v` with `sin (2 π t) v` to `-1 / (2 π)` times the squared length of `v`. -/
theorem IsLoopConnectionForm.apply_zero_const_sin
    {F : LoopConnection (EuclideanSpace ℝ (Fin 1)) s → ℝ → Circle}
    {ϖ : LoopConnection (EuclideanSpace ℝ (Fin 1)) s →
      LoopConnection (EuclideanSpace ℝ (Fin 1)) s [⋀^Fin 2]→L[ℝ] ℝ}
    (hϖ : IsLoopConnectionForm circleInner F ϖ) (hF : IsHolonomy F) {v : EuclideanSpace ℝ (Fin 1)}
    {β : LoopAlgebra (EuclideanSpace ℝ (Fin 1)) s}
    (hβ : ∀ t : ℝ, Vec.vals hs.out β (t : AddCircle (1 : ℝ)) = Real.sin (2 * Real.pi * t) • v) :
    ϖ 0 ![Vec.incl (sub_le_self s zero_le_one) (Vec.const (1 : ℝ) v),
      Vec.incl (sub_le_self s zero_le_one) β] = -(‖v‖ ^ 2) / (2 * Real.pi) := by
  rw [hϖ.apply_zero hF]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hin : ∀ t : ℝ, ∫ u in (0 : ℝ)..t, Real.sin (2 * Real.pi * u) =
      (1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi) := fun t => by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hπ]
    simp [integral_sin, div_eq_inv_mul]
  have hf : ∀ x y : EuclideanSpace ℝ (Fin 1), circleInner.formCLM x y = inner ℝ x y :=
    fun x y => rfl
  have hF : ∀ t : ℝ, HasDerivAt (fun t => ‖v‖ ^ 2 * (-(t * (Real.cos (2 * Real.pi * t) + 1)) /
        (2 * Real.pi) + 2 * Real.sin (2 * Real.pi * t) / (2 * Real.pi) ^ 2))
      (‖v‖ ^ 2 * (t * Real.sin (2 * Real.pi * t) -
        (1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi))) t := fun t => by
    have hl : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    refine (((((hasDerivAt_id t).mul (hl.cos.add_const 1)).neg.div_const _).add
      ((hl.sin.const_mul 2).div_const _)).const_mul _).congr_deriv ?_
    field_simp
    simp only [id]
    ring
  simp only [hβ, Vec.vals_const, intervalIntegral.integral_const, sub_zero,
    intervalIntegral.integral_smul_const, hin, hf, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, conj_trivial]
  rw [intervalIntegral.integral_congr (g := fun t => ‖v‖ ^ 2 * (t * Real.sin (2 * Real.pi * t) -
      (1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi))) fun t _ => by ring,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [one_div, mul_one, Real.cos_two_pi, one_mul, neg_add_rev, Real.sin_two_pi, mul_zero,
    zero_div, add_zero, Real.cos_zero, zero_mul, neg_zero, Real.sin_zero, sub_zero]
  field_simp
  ring

end LieGroup
