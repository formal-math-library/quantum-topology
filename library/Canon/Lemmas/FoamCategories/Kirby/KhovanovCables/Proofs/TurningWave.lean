/-
A wave that runs once round the circle.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A wave that runs once round the circle

The function `turningWave δ a` of the angle is `1` between the angles `0` and `a` and `-1` on the
other part of the circle, and changes in windows of radius `δ` about these two angles.  It increases
with `a`, from `-1` for `a = 0` to `1` for `a = 2π`.

## Main definitions

* `FoamCat.KirbyColour.turnShare δ`: the number of windows about the multiples of `2π` passed.
* `FoamCat.KirbyColour.turningWave δ a`: the wave.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FoamCat.KirbyColour

/-- A function that is positive in the windows of radius `δ` about the multiples of `2π`. -/
def windowBump (δ x : ℝ) : ℝ := expNegInvGlue (Real.cos x - Real.cos δ)

/-- The share of the windows about the multiples of `2π` that lies between `0` and `x`. -/
def turnShare (δ x : ℝ) : ℝ :=
  (∫ t in (0)..x, windowBump δ t) / ∫ t in (0)..(2 * Real.pi), windowBump δ t

variable {δ : ℝ}

theorem contDiff_windowBump (δ : ℝ) : ContDiff ℝ ∞ (windowBump δ) :=
  expNegInvGlue.contDiff.comp (Real.contDiff_cos.sub contDiff_const)

theorem windowBump_nonneg (δ x : ℝ) : 0 ≤ windowBump δ x := expNegInvGlue.nonneg _

theorem windowBump_eq_zero_iff {x : ℝ} : windowBump δ x = 0 ↔ Real.cos x ≤ Real.cos δ :=
  expNegInvGlue.zero_iff_nonpos.trans sub_nonpos

theorem periodic_windowBump (δ : ℝ) : Function.Periodic (windowBump δ) (2 * Real.pi) := fun x => by
  rw [windowBump, Real.cos_periodic x, windowBump]

theorem windowBump_neg (δ x : ℝ) : windowBump δ (-x) = windowBump δ x := by
  rw [windowBump, Real.cos_neg, windowBump]

theorem intervalIntegrable_windowBump (δ a b : ℝ) :
    IntervalIntegrable (windowBump δ) MeasureTheory.volume a b :=
  (contDiff_windowBump δ).continuous.intervalIntegrable _ _

theorem integral_windowBump_pos (h : 0 < δ) (h' : δ < Real.pi) :
    0 < ∫ t in (0)..(2 * Real.pi), windowBump δ t := by
  refine intervalIntegral.integral_pos Real.two_pi_pos
    (contDiff_windowBump δ).continuous.continuousOn (fun t _ => windowBump_nonneg δ t)
    ⟨0, left_mem_Icc.2 Real.two_pi_pos.le, ?_⟩
  exact (windowBump_nonneg δ 0).lt_of_ne' fun h0 => absurd (windowBump_eq_zero_iff.1 h0)
    (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h'.le h))

theorem hasDerivAt_turnShare (δ x : ℝ) : HasDerivAt (turnShare δ)
    (windowBump δ x / ∫ t in (0)..(2 * Real.pi), windowBump δ t) x :=
  (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_windowBump δ 0 x)
    (contDiff_windowBump δ).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (contDiff_windowBump δ).continuous.continuousAt).div_const _

theorem contDiff_turnShare (δ : ℝ) : ContDiff ℝ ∞ (turnShare δ) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_turnShare δ x).differentiableAt, ?_⟩
  rw [show deriv (turnShare δ) = _ from funext fun x => (hasDerivAt_turnShare δ x).deriv]
  exact (contDiff_windowBump δ).div_const _

theorem turnShare_neg (δ x : ℝ) : turnShare δ (-x) = -turnShare δ x := by
  have h := intervalIntegral.integral_comp_neg (f := windowBump δ) (a := 0) (b := x)
  simp only [windowBump_neg, neg_zero] at h
  rw [turnShare, turnShare, h, intervalIntegral.integral_symm, neg_div]

theorem turnShare_zero (δ : ℝ) : turnShare δ 0 = 0 := by simp [turnShare]

theorem turnShare_add_two_pi (h : 0 < δ) (h' : δ < Real.pi) (x : ℝ) :
    turnShare δ (x + 2 * Real.pi) = turnShare δ x + 1 := by
  rw [turnShare, turnShare, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_windowBump δ 0 x) (intervalIntegrable_windowBump δ x (x + 2 * Real.pi)),
    (periodic_windowBump δ).intervalIntegral_add_eq x 0, zero_add, add_div,
    div_self (integral_windowBump_pos h h').ne']

theorem turnShare_add_int_mul (h : 0 < δ) (h' : δ < Real.pi) (x : ℝ) (k : ℤ) :
    turnShare δ (x + k * (2 * Real.pi)) = turnShare δ x + k := by
  have hp : Function.Periodic (fun x => turnShare δ x - x / (2 * Real.pi)) (2 * Real.pi) :=
    fun x => by
      simp only [turnShare_add_two_pi h h', add_div, div_self Real.two_pi_pos.ne']
      ring
  have e := hp.int_mul k x
  simp only [add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at e
  linarith

/-- The share does not change outside the windows. -/
theorem turnShare_eq_of_forall {x y : ℝ} (h : ∀ t ∈ uIcc x y, windowBump δ t = 0) :
    turnShare δ x = turnShare δ y := by
  rw [turnShare, turnShare, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_windowBump δ 0 x) (intervalIntegrable_windowBump δ x y),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h, intervalIntegral.integral_zero,
    add_zero]

/-- The cosine is large in the windows about the multiples of `2π` only. -/
theorem exists_int_abs_lt {x : ℝ} (h : 0 < δ) (hx : Real.cos δ < Real.cos x) :
    ∃ k : ℤ, |x - k * (2 * Real.pi)| < δ := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos x (-Real.pi)
  rw [zsmul_eq_mul] at hk
  refine ⟨k, not_le.1 fun hd => hx.not_ge ?_⟩
  have e : Real.cos x = Real.cos |x - k * (2 * Real.pi)| := by
    rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
  rw [e]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h.le (abs_le.2 ⟨hk.1, by linarith [hk.2]⟩) hd

theorem turnShare_eq_half (h : 0 < δ) (h' : δ < Real.pi) {x : ℝ} (hx : δ ≤ x)
    (hx' : x ≤ 2 * Real.pi - δ) : turnShare δ x = 1 / 2 := by
  have hpi := turnShare_add_two_pi h h' (-Real.pi)
  rw [turnShare_neg, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpi
  rw [turnShare_eq_of_forall (y := Real.pi) fun t ht => windowBump_eq_zero_iff.2 ?_]
  · linarith
  · have h1 : δ ≤ t := (le_inf hx h'.le).trans ht.1
    have h2 : t ≤ 2 * Real.pi - δ := ht.2.trans (sup_le hx' (by linarith))
    rcases le_total t Real.pi with h3 | h3
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h.le h3 h1
    · rw [← Real.cos_two_pi_sub t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h.le (by linarith) (by linarith)

/-- Outside the windows the share is half an odd number. -/
theorem exists_turnShare_eq (h : 0 < δ) (h' : δ < Real.pi) {x : ℝ} (hx : windowBump δ x = 0) :
    ∃ k : ℤ, turnShare δ x = k + 1 / 2 := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos x 0
  rw [zsmul_eq_mul, zero_add] at hk
  have hc := windowBump_eq_zero_iff.1 hx
  rw [← Real.cos_sub_int_mul_two_pi x k] at hc
  set y := x - k * (2 * Real.pi) with hy
  have h1 : δ ≤ y := not_lt.1 fun hd =>
    hc.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi hk.1 h'.le hd)
  have h2 : y ≤ 2 * Real.pi - δ := not_lt.1 fun hd => by
    rw [← Real.cos_two_pi_sub y] at hc
    exact hc.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [hk.2]) h'.le (by linarith))
  refine ⟨k, ?_⟩
  rw [show x = y + k * (2 * Real.pi) by rw [hy]; ring, turnShare_add_int_mul h h',
    turnShare_eq_half h h' h1 h2, add_comm]

theorem monotone_turnShare (h : 0 < δ) (h' : δ < Real.pi) : Monotone (turnShare δ) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_turnShare δ x).differentiableAt) fun x => by
    rw [(hasDerivAt_turnShare δ x).deriv]
    exact div_nonneg (windowBump_nonneg δ x) (integral_windowBump_pos h h').le

/-! ### The wave -/

/-- **The wave** at the time `p.1` and the angle `p.2`. -/
def turningWave (δ : ℝ) (p : ℝ × ℝ) : ℝ := 2 * (turnShare δ p.2 - turnShare δ (p.2 - p.1)) - 1

theorem contDiff_turningWave (δ : ℝ) : ContDiff ℝ ∞ (turningWave δ) :=
  (contDiff_const.mul (((contDiff_turnShare δ).comp contDiff_snd).sub
    ((contDiff_turnShare δ).comp (contDiff_snd.sub contDiff_fst)))).sub contDiff_const

theorem turningWave_add_two_pi (h : 0 < δ) (h' : δ < Real.pi) (a θ : ℝ) :
    turningWave δ (a, θ + 2 * Real.pi) = turningWave δ (a, θ) := by
  simp only [turningWave, turnShare_add_two_pi h h', add_sub_right_comm θ (2 * Real.pi) a]
  ring

theorem turningWave_two_pi (h : 0 < δ) (h' : δ < Real.pi) (θ : ℝ) :
    turningWave δ (2 * Real.pi, θ) = 1 := by
  have e := turnShare_add_two_pi h h' (θ - 2 * Real.pi)
  rw [sub_add_cancel] at e
  simp only [turningWave, e]
  ring

theorem fderiv_turningWave (δ a θ : ℝ) (v : ℝ × ℝ) : fderiv ℝ (turningWave δ) (a, θ) v =
    2 * (windowBump δ θ * v.2 - windowBump δ (θ - a) * (v.2 - v.1)) /
      ∫ t in (0)..(2 * Real.pi), windowBump δ t := by
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, θ) :=
    hasFDerivAt_snd
  have h1 := (hasDerivAt_turnShare δ θ).hasFDerivAt.comp (a, θ) hs
  have h2 := (hasDerivAt_turnShare δ (θ - a)).hasFDerivAt.comp (a, θ) (hs.sub hasFDerivAt_fst)
  refine (DFunLike.congr_fun (((h1.sub h2).const_mul 2).sub_const 1).fderiv v).trans ?_
  simp
  ring

/-- The zeros of the wave are regular. -/
theorem fderiv_turningWave_ne_zero (h : 0 < δ) (h' : δ < Real.pi) {a θ : ℝ}
    (h0 : turningWave δ (a, θ) = 0) : fderiv ℝ (turningWave δ) (a, θ) ≠ 0 := by
  intro e
  have hM := (integral_windowBump_pos h h').ne'
  have h1 := fun v => (fderiv_turningWave δ a θ v).symm.trans (DFunLike.congr_fun e v)
  have h2 := h1 (1, 0)
  have h3 := h1 (1, 1)
  simp [hM] at h2 h3
  obtain ⟨k, hk⟩ := exists_turnShare_eq h h' h2
  obtain ⟨l, hl⟩ := exists_turnShare_eq h h' h3
  rw [turningWave, hk, hl] at h0
  have : (2 * (l - k) - 1 : ℤ) = 0 := by exact_mod_cast (by push_cast; linarith :
    ((2 * (l - k) - 1 : ℤ) : ℝ) = 0)
  omega

/-- Where both windows are away the wave is not zero. -/
theorem turningWave_ne_zero (h : 0 < δ) (h' : δ < Real.pi) {a θ : ℝ} (h1 : windowBump δ θ = 0)
    (h2 : windowBump δ (θ - a) = 0) : turningWave δ (a, θ) ≠ 0 := fun h0 =>
  fderiv_turningWave_ne_zero h h' h0 (ContinuousLinearMap.ext fun v => by
    rw [fderiv_turningWave, h1, h2]
    simp)

/-- The two windows are disjoint if their centres are far apart. -/
theorem windowBump_eq_zero_or (h : 0 < δ) {a : ℝ} (ha : 2 * δ ≤ a) (ha' : a ≤ 2 * Real.pi - 2 * δ)
    (θ : ℝ) : windowBump δ θ = 0 ∨ windowBump δ (θ - a) = 0 := by
  by_contra! hne
  obtain ⟨k, hk⟩ := exists_int_abs_lt h (not_le.1 fun hc => hne.1 (windowBump_eq_zero_iff.2 hc))
  obtain ⟨l, hl⟩ := exists_int_abs_lt h (not_le.1 fun hc => hne.2 (windowBump_eq_zero_iff.2 hc))
  rw [abs_lt] at hk hl
  have h1 : 0 < ((k - l : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  have h2 : ((k - l : ℤ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by push_cast; linarith
  have h3 : (0 : ℝ) < ((k - l : ℤ) : ℝ) := (pos_iff_pos_of_mul_pos h1).2 Real.two_pi_pos
  have h4 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  have h5 : 0 < k - l := by exact_mod_cast h3
  have h6 : k - l < 1 := by exact_mod_cast h4
  omega

/-- If the windows are disjoint the zeros of the wave are regular on the circle. -/
theorem fderiv_turningWave_snd_ne_zero (h : 0 < δ) (h' : δ < Real.pi) {a θ : ℝ} (ha : 2 * δ ≤ a)
    (ha' : a ≤ 2 * Real.pi - 2 * δ) (h0 : turningWave δ (a, θ) = 0) :
    fderiv ℝ (turningWave δ) (a, θ) (0, 1) ≠ 0 := by
  have hM := (integral_windowBump_pos h h').ne'
  intro e
  rw [fderiv_turningWave] at e
  simp [hM] at e
  rcases windowBump_eq_zero_or h ha ha' θ with h1 | h1
  · exact turningWave_ne_zero h h' h1 (by linarith) h0
  · exact turningWave_ne_zero h h' (by linarith) h1 h0

/-- The wave changes in the window that moves. -/
theorem turningWave_eq_of_forall {a b θ : ℝ} (h : ∀ c ∈ uIcc a b, windowBump δ (θ - c) = 0) :
    turningWave δ (a, θ) = turningWave δ (b, θ) := by
  have e : turnShare δ (θ - a) = turnShare δ (θ - b) := turnShare_eq_of_forall fun t ht => by
    rw [← image_const_sub_uIcc] at ht
    obtain ⟨c, hc, rfl⟩ := ht
    exact h c hc
  simp only [turningWave, e]

end FoamCat.KirbyColour

end
