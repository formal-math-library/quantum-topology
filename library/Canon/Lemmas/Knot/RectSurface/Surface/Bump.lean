/-
A periodic bump about a time, and its extension off the circle.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A periodic bump

`circleBump ρ τ η` is one where the direction of `η` is within `ρ` of `τ` and zero where it is
further away than `2 ρ`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

/-- The cosine of the angle from the time `τ` to the direction of `η`. -/
def angleCos (τ : ℝ) (η : ℂ) : ℝ := (η.re * Real.cos τ + η.im * Real.sin τ) / ‖η‖

/-- The bump about the time `τ`. -/
def circleBump (ρ τ : ℝ) (η : ℂ) : ℝ :=
  Real.smoothTransition ((angleCos τ η - Real.cos (2 * ρ)) / (Real.cos ρ - Real.cos (2 * ρ)))

variable {ρ τ : ℝ}

theorem angleCos_exp_mul_I (τ θ : ℝ) : angleCos τ (exp (θ * I)) = Real.cos (θ - τ) := by
  rw [angleCos, norm_exp_ofReal_mul_I, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub,
    div_one]

theorem contDiffAt_angleCos (τ : ℝ) {η : ℂ} (h : η ≠ 0) : ContDiffAt ℝ ∞ (angleCos τ) η :=
  ((reCLM.contDiff.contDiffAt.mul contDiffAt_const).add
    (imCLM.contDiff.contDiffAt.mul contDiffAt_const)).div
    (contDiffAt_id.norm ℝ h) (norm_ne_zero_iff.2 h)

theorem contDiffAt_circleBump (ρ τ : ℝ) {η : ℂ} (h : η ≠ 0) :
    ContDiffAt ℝ ∞ (circleBump ρ τ) η :=
  ContDiffAt.comp (g := Real.smoothTransition) η Real.smoothTransition.contDiff.contDiffAt
    (((contDiffAt_angleCos τ h).sub contDiffAt_const).div_const _)

theorem cos_two_mul_lt_cos (h0 : 0 < ρ) (h1 : 2 * ρ < π) : Real.cos (2 * ρ) < Real.cos ρ :=
  Real.cos_lt_cos_of_nonneg_of_le_pi h0.le h1.le (by linarith)

theorem circleBump_eq_zero (h0 : 0 < ρ) (h1 : 2 * ρ < π) {η : ℂ}
    (h : angleCos τ η ≤ Real.cos (2 * ρ)) : circleBump ρ τ η = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 (cos_two_mul_lt_cos h0 h1)).le)

theorem circleBump_eq_one (h0 : 0 < ρ) (h1 : 2 * ρ < π) {η : ℂ}
    (h : Real.cos ρ ≤ angleCos τ η) : circleBump ρ τ η = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 (cos_two_mul_lt_cos h0 h1))).2
    (by linarith))

/-- A cosine at least `cos r` means an angle of at most `r`, up to whole turns. -/
theorem exists_abs_sub_le_of_cos_le {r θ : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ π)
    (h : Real.cos r ≤ Real.cos θ) : ∃ n : ℤ, |θ - n * (2 * π)| ≤ r := by
  refine ⟨round (θ / (2 * π)), ?_⟩
  have h2 : |θ - round (θ / (2 * π)) * (2 * π)| ≤ π := by
    have := abs_sub_round (θ / (2 * π))
    have e : θ - round (θ / (2 * π)) * (2 * π) = (θ / (2 * π) - round (θ / (2 * π))) * (2 * π) := by
      field_simp
    rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  by_contra hne
  have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi h0 h2 (not_le.1 hne)
  rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi] at h3
  linarith

end Knot.SpineModel

end
