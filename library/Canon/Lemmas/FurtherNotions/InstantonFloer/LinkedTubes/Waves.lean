/-
A smooth square wave, a smooth pulse, and their integral round a circle.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Waves and pulses

## Main definitions

* `FurtherNotions.InstantonFloer.LinkedTubes.wave`: a square wave, which rises from `-1/2` to `1/2` near
  the even numbers.
* `FurtherNotions.InstantonFloer.LinkedTubes.pulse`: a function of period one, which vanishes off the
  integers.

## Main result

* `FurtherNotions.InstantonFloer.LinkedTubes.integral_wave_mul_pulse`: the integral of their product
  round a circle about zero counts the circle once.
-/

open scoped ContDiff
open Set MeasureTheory

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-- A smooth square wave.  It changes its sign along the period one. -/
def wave (ε s : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 + Real.sin (Real.pi * s) / (4 * ε)) - 1 / 2

/-- A smooth function of period one which vanishes off the integers. -/
def pulse (ε s : ℝ) : ℝ :=
  Real.smoothTransition (1 - (Real.sin (Real.pi * s) / (2 * ε)) ^ 2)

variable {ε s : ℝ}

theorem contDiff_wave : ContDiff ℝ ∞ (wave ε) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _))).sub contDiff_const

theorem contDiff_pulse : ContDiff ℝ ∞ (pulse ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).pow 2))

private theorem sin_pi_mul_add_one : Real.sin (Real.pi * (s + 1)) = -Real.sin (Real.pi * s) := by
  rw [mul_add, mul_one, Real.sin_add_pi]

theorem wave_neg : wave ε (-s) = -wave ε s := by
  rw [wave, mul_neg, Real.sin_neg, neg_div, ← sub_eq_add_neg, show 1 / 2 - Real.sin (Real.pi * s) /
    (4 * ε) = 1 - (1 / 2 + Real.sin (Real.pi * s) / (4 * ε)) by ring, Real.smoothTransition_one_sub,
    wave]
  ring

theorem wave_add_one : wave ε (s + 1) = -wave ε s := by
  rw [← wave_neg, wave, sin_pi_mul_add_one, wave, mul_neg, Real.sin_neg]

theorem pulse_add_one : pulse ε (s + 1) = pulse ε s := by
  rw [pulse, sin_pi_mul_add_one, neg_div, neg_sq, pulse]

theorem pulse_nonneg : 0 ≤ pulse ε s := Real.smoothTransition.nonneg _

/-- A lower bound of the sine. -/
private theorem two_mul_le_sin (h0 : 0 ≤ s) (h : s ≤ 1 / 2) : 2 * s ≤ Real.sin (Real.pi * s) := by
  have hπ := Real.pi_pos
  have h1 := Real.mul_le_sin (x := Real.pi * s) (by positivity) (by nlinarith)
  rwa [← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at h1

theorem wave_eq_half (hε : 0 < ε) (hs : ε ≤ s) (hs' : s ≤ 1 / 2) : wave ε s = 1 / 2 := by
  have h1 := two_mul_le_sin (hε.le.trans hs) hs'
  have h2 : 1 / 2 ≤ Real.sin (Real.pi * s) / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [wave, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem pulse_eq_zero (hε : 0 < ε) (hs : ε ≤ |s|) (hs' : |s| ≤ 1 / 2) : pulse ε s = 0 := by
  have h1 := two_mul_le_sin (abs_nonneg s) hs'
  have h2 : (Real.sin (Real.pi * s) / (2 * ε)) ^ 2 = (Real.sin (Real.pi * |s|) / (2 * ε)) ^ 2 := by
    rcases abs_choice s with h | h <;> rw [h]
    rw [mul_neg, Real.sin_neg, neg_div, neg_sq]
  have h3 : 1 ≤ Real.sin (Real.pi * |s|) / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [h2]
  nlinarith

/-- The integral of the pulse is positive. -/
theorem integral_pulse_pos : 0 < ∫ s in (-(1 / 2) : ℝ)..1 / 2, pulse ε s := by
  refine intervalIntegral.integral_pos (by norm_num) contDiff_pulse.continuous.continuousOn
    (fun _ _ => pulse_nonneg) ⟨0, by norm_num, ?_⟩
  exact Real.smoothTransition.pos_of_pos (by simp)

/-- The wave rises on the middle of the period. -/
theorem deriv_wave_nonneg (hε : 0 < ε) (hs : |s| ≤ 1 / 2) : 0 ≤ deriv (wave ε) s := by
  have hπ := Real.pi_pos
  have hs := abs_le.1 hs
  have h1 : HasDerivAt (fun s => 1 / 2 + Real.sin (Real.pi * s) / (4 * ε))
      (Real.cos (Real.pi * s) * Real.pi / (4 * ε)) s := by
    simpa using ((((hasDerivAt_id s).const_mul Real.pi).sin).div_const (4 * ε)).const_add (1 / 2)
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (1 / 2 + Real.sin (Real.pi * s) / (4 * ε))).hasDerivAt
  have h4 : HasDerivAt (wave ε) _ s := (HasDerivAt.comp s h2 h1).sub_const (1 / 2)
  rw [h4.deriv]
  have h3 := Real.cos_nonneg_of_mem_Icc (x := Real.pi * s) ⟨by nlinarith, by nlinarith⟩
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)

/-- The wave is constant off the integers. -/
theorem deriv_wave_eq_zero (hε : 0 < ε) (hs : ε ≤ |s|) (hs' : |s| ≤ 1 / 2) :
    deriv (wave ε) s = 0 := by
  have h1 (x : ℝ) : wave ε x ∈ Icc (-(1 / 2)) (1 / 2) := by
    rw [wave]
    exact ⟨by linarith [Real.smoothTransition.nonneg (1 / 2 + Real.sin (Real.pi * x) / (4 * ε))],
      by linarith [Real.smoothTransition.le_one (1 / 2 + Real.sin (Real.pi * x) / (4 * ε))]⟩
  have h2 := wave_eq_half hε hs hs'
  rcases abs_choice s with h | h <;> rw [h] at h2
  · exact IsLocalMax.deriv_eq_zero (.of_forall fun x => (h1 x).2.trans_eq h2.symm)
  · rw [wave_neg] at h2
    exact IsLocalMin.deriv_eq_zero (.of_forall fun x => le_trans (by linarith) (h1 x).1)

/-- On the right half of a circle about zero the wave is constant where the pulse is not zero. -/
private theorem wave_mul_pulse (hε : 0 < ε) (hε' : ε ≤ 1 / 32) {a b t : ℝ} (ha : |a| ≤ 1 / 8)
    (hb : |b| ≤ 1 / 8) (ht : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    wave ε (a + Real.cos t / 4) * pulse ε (b + Real.sin t / 4) * (Real.cos t / 4) =
      pulse ε (b + Real.sin t / 4) * (Real.cos t / 4) / 2 := by
  have ha := abs_le.1 ha
  have hb := abs_le.1 hb
  have h1 := Real.cos_nonneg_of_mem_Icc ht
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 := Real.sin_le_one t
  have h4 := Real.neg_one_le_sin t
  have h5 := Real.cos_le_one t
  by_cases h : ε ≤ |b + Real.sin t / 4|
  · rw [pulse_eq_zero hε h (abs_le.2 ⟨by linarith, by linarith⟩)]
    simp
  · have h6 := abs_lt.1 (not_le.1 h)
    have h7 : 5 / 8 ≤ Real.cos t := by nlinarith
    rw [wave_eq_half hε (by linarith) (by linarith)]
    ring

/-- **The integral round a circle** about zero counts the circle once. -/
theorem integral_wave_mul_pulse (hε : 0 < ε) (hε' : ε ≤ 1 / 32) {a b : ℝ} (ha : |a| ≤ 1 / 8)
    (hb : |b| ≤ 1 / 8) : ∫ t in (0 : ℝ)..2 * Real.pi,
      wave ε (a + Real.cos t / 4) * pulse ε (b + Real.sin t / 4) * (Real.cos t / 4) =
        ∫ s in (-(1 / 2) : ℝ)..1 / 2, pulse ε s := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun t =>
    wave ε (a + Real.cos t / 4) * pulse ε (b + Real.sin t / 4) * (Real.cos t / 4)
  set g : ℝ → ℝ := fun t => pulse ε (b + Real.sin t / 4) * (Real.cos t / 4)
  have hw := (contDiff_wave (ε := ε)).continuous
  have hp := (contDiff_pulse (ε := ε)).continuous
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have h1 : Function.Periodic f (2 * Real.pi) := fun t => by
    simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2 := h1.intervalIntegral_add_eq 0 (-(Real.pi / 2))
  rw [zero_add] at h2
  have h3 : ∫ t in -(Real.pi / 2)..Real.pi / 2, f t = ∫ t in -(Real.pi / 2)..Real.pi / 2, g t / 2 :=
    intervalIntegral.integral_congr fun t ht =>
      wave_mul_pulse hε hε' ha hb (by rwa [uIcc_of_le (by linarith)] at ht)
  have h4 : ∫ t in Real.pi / 2..-(Real.pi / 2) + 2 * Real.pi, f t =
      ∫ t in -(Real.pi / 2)..Real.pi / 2, g t / 2 := by
    have h5 := intervalIntegral.integral_comp_sub_left (a := -(Real.pi / 2)) (b := Real.pi / 2) f
      Real.pi
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      show Real.pi - -(Real.pi / 2) = -(Real.pi / 2) + 2 * Real.pi by ring] at h5
    rw [← h5]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h6 := wave_mul_pulse hε hε' (a := -a) (by rwa [abs_neg]) hb
      (by rwa [uIcc_of_le (by linarith)] at ht)
    simp only [f, Real.cos_pi_sub, Real.sin_pi_sub]
    rw [← h6, show a + -Real.cos t / 4 = -(-a + Real.cos t / 4) by ring, wave_neg]
    ring
  have h5 : ∫ t in -(Real.pi / 2)..Real.pi / 2, g t = ∫ s in b - 1 / 4..b + 1 / 4, pulse ε s := by
    have h6 := intervalIntegral.integral_comp_mul_deriv (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (f := fun t => b + Real.sin t / 4) (f' := fun t => Real.cos t / 4) (g := pulse ε)
      (fun t _ => ((Real.hasDerivAt_sin t).div_const 4).const_add b) (by fun_prop) hp
    simpa [Real.sin_pi_div_two, Real.sin_neg, neg_div, ← sub_eq_add_neg] using h6
  have hb := abs_le.1 hb
  have hi (a b : ℝ) : IntervalIntegrable (pulse ε) volume a b := hp.intervalIntegrable a b
  have h6 : ∫ s in (-(1 / 2) : ℝ)..b - 1 / 4, pulse ε s = 0 :=
    (intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      exact pulse_eq_zero hε (by rw [abs_of_nonpos] <;> linarith [hs.2])
        (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)).trans intervalIntegral.integral_zero
  have h7 : ∫ s in b + 1 / 4..(1 / 2 : ℝ), pulse ε s = 0 :=
    (intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      exact pulse_eq_zero hε (by rw [abs_of_nonneg] <;> linarith [hs.1])
        (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)).trans intervalIntegral.integral_zero
  have h8 := intervalIntegral.integral_add_adjacent_intervals (hi (-(1 / 2)) (b - 1 / 4))
    (hi (b - 1 / 4) (b + 1 / 4))
  have h9 := intervalIntegral.integral_add_adjacent_intervals (hi (-(1 / 2)) (b + 1 / 4))
    (hi (b + 1 / 4) (1 / 2))
  rw [h2, ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ (Real.pi / 2))
    (hf.intervalIntegrable _ _), h3, h4, intervalIntegral.integral_div, add_halves, h5]
  linarith

end FurtherNotions.InstantonFloer.LinkedTubes
