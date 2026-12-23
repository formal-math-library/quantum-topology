/-
An angle that is small at the ends of the interval, with exponentially large second derivatives.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A rough angle

The function `θ` on `(0, 1)` with derivative `π cos (π s) · r sin (exp (1/r))`, `r = sin (π s)`, is
`O(r²)`, has a bounded derivative and is symmetric under `s ↦ 1 - s`, but its second derivative
is not bounded by any power of `s`.

## Main definitions

* `KapustinWitten.NahmSlab.angle`, `KapustinWitten.NahmSlab.angleRate`: `θ` and its derivative.

## Main results

* `KapustinWitten.NahmSlab.exists_angleRate`: points where the second derivative is large.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace KapustinWitten.NahmSlab

/-- The function `r sin (exp (1/r))`. -/
def wave (r : ℝ) : ℝ := r * sin (exp r⁻¹)

/-- It is at most `|r|`. -/
theorem abs_wave_le (r : ℝ) : |wave r| ≤ |r| := by
  rw [wave, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg r) (abs_sin_le_one _)

/-- It is smooth away from `0`. -/
theorem contDiffAt_wave {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ wave r :=
  contDiffAt_id.mul (contDiffAt_inv ℝ hr).exp.sin

/-- It is continuous. -/
theorem continuous_wave : Continuous wave := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  rcases eq_or_ne r 0 with rfl | hr
  · have h : Tendsto wave (𝓝 0) (𝓝 0) :=
      squeeze_zero_norm abs_wave_le (by simpa using (continuous_abs.tendsto (0 : ℝ)))
    simpa [ContinuousAt, wave] using h
  · exact (contDiffAt_wave hr).continuousAt

/-- Its derivative. -/
theorem hasDerivAt_wave {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt wave (sin (exp r⁻¹) - r⁻¹ * exp r⁻¹ * cos (exp r⁻¹)) r := by
  refine ((hasDerivAt_id r).mul (hasDerivAt_inv hr).exp.sin).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The integral of `wave` from `0`. -/
def waveIntegral (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, wave x

/-- Its derivative is `wave`. -/
theorem hasDerivAt_waveIntegral (r : ℝ) : HasDerivAt waveIntegral (wave r) r :=
  (continuous_wave.integral_hasStrictDerivAt 0 r).hasDerivAt

/-- It is `O(r²)`. -/
theorem abs_waveIntegral_le {r : ℝ} (hr : 0 ≤ r) : |waveIntegral r| ≤ r ^ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (f := wave)
    (C := r) fun x hx => by
      rw [uIoc_of_le hr] at hx
      exact (abs_wave_le x).trans ((abs_of_pos hx.1).le.trans hx.2)
  rw [sub_zero, abs_of_nonneg hr, ← sq] at h
  exact h

/-- The angle `θ`. -/
def angle (s : ℝ) : ℝ := waveIntegral (sin (π * s))

/-- The derivative of the angle. -/
def angleRate (s : ℝ) : ℝ := π * cos (π * s) * wave (sin (π * s))

/-- It is the derivative. -/
theorem hasDerivAt_angle (s : ℝ) : HasDerivAt angle (angleRate s) s := by
  refine ((hasDerivAt_waveIntegral (sin (π * s))).comp s
    ((hasDerivAt_id s).const_mul π).sin).congr_deriv ?_
  simp only [angleRate, id]
  ring

/-- The angle is symmetric. -/
theorem angle_one_sub (s : ℝ) : angle (1 - s) = angle s := by
  rw [angle, mul_one_sub, sin_pi_sub, angle]

/-- Its derivative is antisymmetric. -/
theorem angleRate_one_sub (s : ℝ) : angleRate (1 - s) = -angleRate s := by
  rw [angleRate, mul_one_sub, sin_pi_sub, cos_pi_sub, angleRate]
  ring

/-- The sine is positive inside the interval. -/
theorem sin_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * s) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs.1) (by nlinarith [pi_pos, hs.2])

/-- The angle is `O(sin² (π s))`. -/
theorem abs_angle_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : |angle s| ≤ sin (π * s) ^ 2 :=
  abs_waveIntegral_le (sin_pos hs).le

/-- Its derivative is bounded. -/
theorem abs_angleRate_le (s : ℝ) : |angleRate s| ≤ π := by
  rw [angleRate, abs_mul, abs_mul, abs_of_pos pi_pos]
  have h1 := abs_cos_le_one (π * s)
  have h2 := (abs_wave_le (sin (π * s))).trans (abs_sin_le_one _)
  nlinarith [pi_pos, abs_nonneg (cos (π * s)), abs_nonneg (wave (sin (π * s))),
    mul_le_one₀ h1 (abs_nonneg _) h2]

/-- The derivative of the angle is smooth inside the interval. -/
theorem contDiffOn_angleRate : ContDiffOn ℝ ∞ angleRate (Ioo 0 1) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => π * s := contDiff_const.mul contDiff_id
  exact fun s hs => ((contDiff_const.mul h.cos).contDiffAt.mul
    ((contDiffAt_wave (sin_pos hs).ne').comp s h.sin.contDiffAt)).contDiffWithinAt

/-- The angle is smooth inside the interval. -/
theorem contDiffOn_angle : ContDiffOn ℝ ∞ angle (Ioo 0 1) := by
  refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
    ⟨fun s _ => (hasDerivAt_angle s).differentiableAt.differentiableWithinAt, ?_⟩
  rw [show deriv angle = angleRate from funext fun s => (hasDerivAt_angle s).deriv]
  exact contDiffOn_angleRate

/-- **The second derivative is not bounded by a power.**  For large `n` there are points `s` near
`0` where the angle has derivative `0` and second derivative `-π² cos² (π s) r⁻¹ 2 π n`,
`r = sin (π s) = 1 / log (2 π n)`. -/
theorem exists_angleRate {n : ℕ} (hn : 1 ≤ n) (hn' : 1 < log (2 * π * n)) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), sin (π * s) = (log (2 * π * n))⁻¹ ∧ angleRate s = 0 ∧
      HasDerivAt angleRate (-(π * cos (π * s)) ^ 2 * (log (2 * π * n) * (2 * π * n))) s := by
  have hpos : (0 : ℝ) < 2 * π * n := by positivity
  have hl : 0 < (log (2 * π * n))⁻¹ := inv_pos.2 (by linarith)
  have hl1 : (log (2 * π * n))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn'
  set s := arcsin (log (2 * π * n))⁻¹ / π with hs
  have h1 : π * s = arcsin (log (2 * π * n))⁻¹ := by rw [hs]; field_simp
  have h2 : sin (π * s) = (log (2 * π * n))⁻¹ := by
    rw [h1, sin_arcsin (by linarith) hl1.le]
  have he : exp (sin (π * s))⁻¹ = n * (2 * π) := by
    rw [h2, inv_inv, exp_log hpos]; ring
  have e0 : sin (n * (2 * π)) = 0 := by simpa using sin_periodic.nat_mul_eq n
  have e1 : cos (n * (2 * π)) = 1 := cos_nat_mul_two_pi n
  refine ⟨s, ⟨div_pos (arcsin_pos.2 hl) pi_pos, ?_⟩, h2, by simp [angleRate, wave, he, e0], ?_⟩
  · rw [hs, div_lt_iff₀ pi_pos]
    have := (arcsin_lt_pi_div_two).2 hl1
    linarith
  · have hw := (hasDerivAt_wave (h2 ▸ hl.ne')).comp s ((hasDerivAt_id s).const_mul π).sin
    refine ((((hasDerivAt_id s).const_mul π).cos.const_mul π).mul hw).congr_deriv ?_
    simp only [id, Function.comp_apply, wave, he, e0, e1]
    rw [h2, inv_inv]
    ring

end KapustinWitten.NahmSlab

end
