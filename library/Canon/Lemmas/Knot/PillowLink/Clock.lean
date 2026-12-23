/-
A smooth clock that runs during every second half period and rests in between.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A clock with rests

`Knot.PillowLink.clock` is a smooth nondecreasing function of the line that grows from `0` to `1` on
`[0, π]`, rests on `[π, 2π]` and repeats this with the period `2π`.  With it a curve can run through
a corner smoothly: it comes to rest there in all directions but one.

## Main definitions and results

* `Knot.PillowLink.clock`, `Knot.PillowLink.contDiff_clock`, `Knot.PillowLink.hasDerivAt_clock`
* `Knot.PillowLink.clock_add_two_pi`, `Knot.PillowLink.clock_eq_one`,
  `Knot.PillowLink.strictMonoOn_clock`, `Knot.PillowLink.clock_pi_sub`
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace Knot.PillowLink

/-- The speed of the clock, up to a constant: positive exactly where the sine is positive. -/
def speed (s : ℝ) : ℝ := expNegInvGlue (sin s)

/-- The speed is a smooth function. -/
theorem contDiff_speed : ContDiff ℝ ∞ speed := expNegInvGlue.contDiff.comp contDiff_sin

/-- The clock runs exactly while the sine is positive. -/
theorem speed_pos_iff {s : ℝ} : 0 < speed s ↔ 0 < sin s :=
  ⟨fun h => not_le.1 fun h' => h.ne' (expNegInvGlue.zero_of_nonpos h'), expNegInvGlue.pos_of_pos⟩

/-- The speed is nowhere negative. -/
theorem speed_nonneg (s : ℝ) : 0 ≤ speed s := expNegInvGlue.nonneg _

/-- The clock runs during `(0, π)`. -/
theorem speed_pos {s : ℝ} (hs : s ∈ Ioo 0 π) : 0 < speed s :=
  speed_pos_iff.2 (sin_pos_of_pos_of_lt_pi hs.1 hs.2)

/-- The clock rests during `[-π, 0]`. -/
theorem speed_eq_zero {s : ℝ} (hs : s ∈ Icc (-π) 0) : speed s = 0 :=
  expNegInvGlue.zero_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hs.2 hs.1)

/-- The time that the clock would show after half a period without normalisation. -/
def total : ℝ := ∫ s in (0 : ℝ)..π, speed s

/-- Integrals of the speed exist. -/
theorem intervalIntegrable_speed (a b : ℝ) :
    IntervalIntegrable speed MeasureTheory.volume a b :=
  contDiff_speed.continuous.intervalIntegrable a b

/-- The clock makes progress. -/
theorem total_pos : 0 < total :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_speed _ _)
    (fun _ hs => speed_pos hs) pi_pos

/-- The clock: it grows from `0` to `1` on `[0, π]` and rests on `[π, 2π]`, with period `2π`. -/
def clock (t : ℝ) : ℝ := total⁻¹ * ∫ s in (0 : ℝ)..t, speed s

/-- The derivative of the clock. -/
theorem hasDerivAt_clock (t : ℝ) : HasDerivAt clock (total⁻¹ * speed t) t :=
  (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_speed _ _)
    contDiff_speed.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    contDiff_speed.continuous.continuousAt).const_mul _

/-- The clock is smooth. -/
theorem contDiff_clock : ContDiff ℝ ∞ clock := by
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_clock t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_clock t).deriv]
  exact contDiff_const.mul contDiff_speed

/-- The difference of two times is the integral of the speed. -/
theorem clock_sub_clock (a b : ℝ) : clock b - clock a = total⁻¹ * ∫ s in a..b, speed s := by
  rw [clock, clock, ← mul_sub,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_speed _ _)
      (intervalIntegrable_speed _ _)]

/-- The clock starts at zero. -/
@[simp]
theorem clock_zero : clock 0 = 0 := by simp [clock]

/-- The clock rests at zero during `[-π, 0]`. -/
theorem clock_eq_zero {t : ℝ} (ht : t ∈ Icc (-π) 0) : clock t = 0 := by
  rw [clock, intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_]
  · simp
  rw [uIcc_of_ge ht.2] at hs
  exact speed_eq_zero ⟨ht.1.trans hs.1, hs.2⟩

/-- After half a period the clock shows one. -/
@[simp]
theorem clock_pi : clock π = 1 := inv_mul_cancel₀ total_pos.ne'

/-- In a whole period the clock advances by one. -/
theorem clock_add_two_pi (t : ℝ) : clock (t + 2 * π) = clock t + 1 := by
  have hp : Function.Periodic speed (2 * π) := fun s => by rw [speed, speed, sin_add_two_pi]
  have h : clock (t + 2 * π) - clock t = clock (-π + 2 * π) - clock (-π) := by
    rw [clock_sub_clock, clock_sub_clock, hp.intervalIntegral_add_eq t (-π)]
  rw [clock_eq_zero ⟨le_rfl, by linarith [pi_pos]⟩, show -π + 2 * π = π by ring, clock_pi] at h
  linarith

/-- Whole periods advance the clock by whole numbers. -/
theorem clock_add_int_mul_two_pi (t : ℝ) (k : ℤ) : clock (t + k * (2 * π)) = clock t + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k hk =>
    rw [show t + ((k + 1 : ℤ) : ℝ) * (2 * π) = t + (k : ℤ) * (2 * π) + 2 * π by push_cast; ring,
      clock_add_two_pi, hk]
    push_cast
    ring
  | pred k hk =>
    have h := clock_add_two_pi (t + ((-k - 1 : ℤ) : ℝ) * (2 * π))
    rw [show t + ((-k - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = t + (-k : ℤ) * (2 * π) by push_cast; ring,
      hk] at h
    push_cast at h ⊢
    linarith

/-- The clock rests at one during `[π, 2π]`. -/
theorem clock_eq_one {t : ℝ} (ht : t ∈ Icc π (2 * π)) : clock t = 1 := by
  have h := clock_add_two_pi (t - 2 * π)
  rwa [sub_add_cancel, clock_eq_zero (t := t - 2 * π) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    zero_add] at h

/-- The clock runs forward during `[0, π]`. -/
theorem strictMonoOn_clock : StrictMonoOn clock (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_clock.continuous.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_clock t).deriv]
  exact mul_pos (inv_pos.2 total_pos) (speed_pos ht)

/-- The two halves of the run are mirror images. -/
theorem clock_pi_sub (t : ℝ) : clock (π - t) = 1 - clock t := by
  have h := clock_sub_clock (π - t) π
  rw [clock_pi] at h
  have h2 : ∫ s in (π - t)..π, speed s = ∫ s in (0 : ℝ)..t, speed s := by
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) speed π
    rw [sub_zero] at h3
    rw [← h3]
    exact intervalIntegral.integral_congr fun s _ => by simp only [speed, sin_pi_sub]
  rw [h2] at h
  rw [clock] at h ⊢
  simp only [clock]
  linarith

end Knot.PillowLink
