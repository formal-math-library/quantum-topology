/-
A smooth function with the sign of its argument that is constant off a small interval.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Saturation

For every `r > 0` there is a smooth function that is a positive multiple of its argument, increases
at zero and is constant on both sides of the interval from `-r` to `r`.

## Main results

* `FurtherProofs.PropertyP.exists_saturation`
-/

open Filter Topology
open scoped ContDiff

namespace FurtherProofs.PropertyP

/-- **Saturation.** -/
theorem exists_saturation {r : ℝ} (hr : 0 < r) : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧
    (∀ p, ∃ k > 0, b p = k * p) ∧ deriv b 0 ≠ 0 ∧ ∀ p, r ≤ |p| → deriv b p = 0 := by
  set g : ℝ → ℝ := fun p => p ^ 2 + (1 - Real.smoothTransition (4 * p ^ 2 / r ^ 2))
  have hg : ContDiff ℝ ∞ g := (contDiff_id.pow 2).add (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).div_const _)))
  have hpos : ∀ p, 0 < g p := fun p => by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [g]
    · exact add_pos_of_pos_of_nonneg (by positivity)
        (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hk : ContDiff ℝ ∞ fun p => (√(g p))⁻¹ :=
    (hg.sqrt fun p => (hpos p).ne').inv fun p => (Real.sqrt_pos.2 (hpos p)).ne'
  refine ⟨fun p => (√(g p))⁻¹ * p, hk.mul contDiff_id, fun p =>
    ⟨_, inv_pos.2 (Real.sqrt_pos.2 (hpos p)), rfl⟩, ?_, fun p hp => ?_⟩
  · have h := ((hk.differentiable (by simp) 0).hasDerivAt).fun_mul (hasDerivAt_id 0)
    simp only [id] at h
    rw [h.deriv, mul_zero, zero_add, mul_one]
    exact (inv_pos.2 (Real.sqrt_pos.2 (hpos 0))).ne'
  · have h0 : ∀ y, r / 2 < |y| → (√(g y))⁻¹ * y = |y|⁻¹ * y := fun y hy => by
      have h1 : 1 ≤ 4 * y ^ 2 / r ^ 2 := by
        rw [one_le_div (by positivity), ← sq_abs y]
        nlinarith
      simp only [g, Real.smoothTransition.one_of_one_le h1, sub_self, add_zero, Real.sqrt_sq_eq_abs]
    have h1 : ∃ c : ℝ, (fun p => (√(g p))⁻¹ * p) =ᶠ[𝓝 p] fun _ => c := by
      rcases le_abs.1 hp with h | h
      · refine ⟨1, ?_⟩
        filter_upwards [eventually_gt_nhds (show r / 2 < p by linarith)] with y hy
        rw [h0 y (hy.trans_le (le_abs_self y)), abs_of_pos (by linarith),
          inv_mul_cancel₀ (by linarith)]
      · refine ⟨-1, ?_⟩
        filter_upwards [eventually_lt_nhds (show p < -(r / 2) by linarith)] with y hy
        rw [h0 y ((lt_neg.1 hy).trans_le (neg_le_abs y)), abs_of_neg (by linarith), inv_neg,
          neg_mul, inv_mul_cancel₀ (by linarith)]
    obtain ⟨c, hc⟩ := h1
    rw [hc.deriv_eq, deriv_const]

end FurtherProofs.PropertyP
