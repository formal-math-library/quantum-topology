/-
The symmetries and the closed form of the volume function of the figure-eight knot.
-/
import Canon.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.FigureEightClosedForm
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The volume function of the figure-eight knot: symmetries and closed form

The volume `Hyperbolic.figureEightVolume y` is an integral that runs from `0` to the distance of
`y` from the multiples of `π`, the norm of `y` in the circle `ℝ / πℤ`.  So it is even and has the
period `π`, and for `|y| ≤ π/2` the integral runs to `|y|`.

For every real `y` it is `2 (Λ(θ + y) + Λ(θ - y))` with `θ = arccos (cos 2y - 1/2) / 2`, where the
arccosine of a number below `-1` is `π`.

## Main results

* `Hyperbolic.figureEightVolume_of_abs_le`: the integral for `|y| ≤ π/2`.
* `Hyperbolic.figureEightVolume_neg`, `Hyperbolic.figureEightVolume_add_int_mul_pi`: the symmetries.
* `Hyperbolic.figureEightVolume_eq_two_mul_lobachevsky`: the closed form.
-/

open Real

namespace Hyperbolic

/-- The distance of `y` from the nearest multiple of `π` is the norm of `y` in `ℝ / πℤ`. -/
theorem abs_sub_round_div_pi_mul_pi (y : ℝ) :
    |y - round (y / π) * π| = ‖(y : AddCircle π)‖ := by
  rw [AddCircle.norm_eq, div_eq_inv_mul]

/-- The volume function of the figure-eight knot at `y` is an integral that runs to the norm of
`y` in `ℝ / πℤ`. -/
theorem figureEightVolume_eq_norm (y : ℝ) :
    figureEightVolume y = 6 * lobachevsky (π / 3) -
      2 * ∫ t in (0 : ℝ)..‖(y : AddCircle π)‖, log ‖figureEightVolume.longitude t‖ := by
  rw [figureEightVolume, abs_sub_round_div_pi_mul_pi]

/-- For `|y| ≤ π/2` the volume function of the figure-eight knot is the integral from `0` to
`|y|`. -/
theorem figureEightVolume_of_abs_le {y : ℝ} (hy : |y| ≤ π / 2) :
    figureEightVolume y = 6 * lobachevsky (π / 3) -
      2 * ∫ t in (0 : ℝ)..|y|, log ‖figureEightVolume.longitude t‖ := by
  rw [figureEightVolume_eq_norm, (AddCircle.norm_coe_eq_abs_iff π Real.pi_ne_zero).2
    (by rwa [abs_of_pos Real.pi_pos])]

/-- The volume function of the figure-eight knot is even. -/
theorem figureEightVolume_neg (y : ℝ) : figureEightVolume (-y) = figureEightVolume y := by
  rw [figureEightVolume_eq_norm, figureEightVolume_eq_norm, AddCircle.coe_neg, norm_neg]

/-- The volume function of the figure-eight knot has the period `π`. -/
theorem figureEightVolume_add_int_mul_pi (y : ℝ) (n : ℤ) :
    figureEightVolume (y + n * π) = figureEightVolume y := by
  have h : ((y + n * π : ℝ) : AddCircle π) = (y : AddCircle π) := by
    rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨n, zsmul_eq_mul _ _⟩
  rw [figureEightVolume_eq_norm, figureEightVolume_eq_norm, h]

/-- The volume function of the figure-eight knot vanishes on `[π/3, π/2]`: there the eigenvalue of
the longitude has modulus `1`, and the integral over `[0, π/3]` is half the volume `6 Λ(π/3)`. -/
theorem figureEightVolume_eq_zero_of_le {y : ℝ} (h1 : π / 3 ≤ y) (h2 : y ≤ π / 2) :
    figureEightVolume y = 0 := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ y := by linarith
  have hc := FigureEightLongitude.continuous_log_norm (Z := figureEightVolume.longitude)
    fun _ => rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 3))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (π / 3) y)
  have hzero := FigureEightLongitude.integral_log_norm_eq_zero (Z := figureEightVolume.longitude)
    (fun _ => rfl) le_rfl h1 (by linarith)
  have h3 := FigureEightLongitude.two_mul_integral_log_norm_pi_div_three
    (Z := figureEightVolume.longitude) fun _ => rfl
  rw [figureEightVolume_of_abs_le (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
  linarith

/-- The closed form on `[0, π/2]`. -/
private theorem eq_two_mul_lobachevsky_of_nonneg {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 2) :
    figureEightVolume y = 2 * (lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 + y) +
      lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 - y)) := by
  have hpi := Real.pi_pos
  rcases le_total y (π / 3) with h | h
  · rw [figureEightVolume_of_abs_le (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
    exact FigureEightLongitude.sub_two_mul_integral_log_norm_eq (fun _ => rfl) h0 h
  · have hcos : cos (2 * y) ≤ -(1 / 2) := by
      rw [← FigureEightLongitude.cos_two_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    have hpi2 : lobachevsky (π / 2 - y) = -lobachevsky (π / 2 + y) := by
      rw [← lobachevsky_neg, ← lobachevsky_add_pi (-(π / 2 + y))]
      congr 1
      ring
    rw [figureEightVolume_eq_zero_of_le h hy, Real.arccos_of_le_neg_one (by linarith), hpi2,
      add_neg_cancel, mul_zero]

/-- The closed form of the volume function of the figure-eight knot: for every real `y` it is
`2 (Λ(θ + y) + Λ(θ - y))`, where `θ = arccos (cos 2y - 1/2) / 2`. -/
theorem figureEightVolume_eq_two_mul_lobachevsky (y : ℝ) :
    figureEightVolume y = 2 * (lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 + y) +
      lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 - y)) := by
  have hpi := Real.pi_pos
  have hper : Function.Periodic lobachevsky π := lobachevsky_add_pi
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |y - n * π| ≤ π / 2 := by
    refine ⟨round (y / π), ?_⟩
    rw [abs_sub_round_div_pi_mul_pi]
    simpa [abs_of_pos hpi] using AddCircle.norm_le_half_period π hpi.ne' (x := (y : AddCircle π))
  obtain ⟨z, rfl⟩ : ∃ z, y = z + n * π := ⟨y - n * π, by ring⟩
  rw [add_sub_cancel_right] at hn
  have hcos : cos (2 * (z + n * π)) = cos (2 * z) := by
    rw [show 2 * (z + n * π) = 2 * z + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  have hminus (θ : ℝ) : lobachevsky (θ - (z + n * π)) = lobachevsky (θ - z) := by
    rw [← sub_sub, hper.sub_int_mul_eq]
  have hplus (θ : ℝ) : lobachevsky (θ + (z + n * π)) = lobachevsky (θ + z) := by
    rw [← add_assoc, hper.int_mul n]
  rw [figureEightVolume_add_int_mul_pi, hcos, hminus, hplus]
  rcases le_total 0 z with h | h
  · exact eq_two_mul_lobachevsky_of_nonneg h (by rwa [abs_of_nonneg h] at hn)
  · have h' := eq_two_mul_lobachevsky_of_nonneg (neg_nonneg.2 h) (by rwa [abs_of_nonpos h] at hn)
    rw [figureEightVolume_neg, mul_neg, Real.cos_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h'
    rw [h', add_comm (lobachevsky _)]

end Hyperbolic
