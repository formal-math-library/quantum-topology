/-
An angle which turns quickly.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPair
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An angle which turns quickly

The angle `quickAngle` is smooth and odd.  It is linear in the middle, grows faster than the time up
to some time, and then more slowly up to the time one.

## Main results

* `FurtherProofs.PropertyP.contDiff_quickAngle`, `FurtherProofs.PropertyP.quickAngle_neg`
* `FurtherProofs.PropertyP.lt_quickAngle`: the angle is ahead of the time.
* `FurtherProofs.PropertyP.exists_quickAngle_eq_mul`: the angle is linear in the middle.
* `FurtherProofs.PropertyP.exists_lt_deriv_quickAngle`: it is fast first and slow afterwards.
-/

open scoped ContDiff
open Set Real MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The speed of the angle, up to a factor. -/
private def quickSpeed (u : ℝ) : ℝ := smoothTransition (2 - 2 * u ^ 2)

private theorem contDiff_quickSpeed : ContDiff ℝ ∞ quickSpeed :=
  smoothTransition.contDiff.comp (by fun_prop)

private theorem quickSpeed_eq_one {u : ℝ} (h : |u| ≤ 7 / 10) : quickSpeed u = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs u, abs_nonneg u])

private theorem quickSpeed_eq_zero {u : ℝ} (h : 1 ≤ |u|) : quickSpeed u = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, abs_nonneg u])

private theorem quickSpeed_pos {u : ℝ} (h : |u| < 1) : 0 < quickSpeed u :=
  smoothTransition.pos_of_pos (by nlinarith [sq_abs u, abs_nonneg u])

private theorem quickSpeed_anti {u v : ℝ} (h : |u| ≤ |v|) : quickSpeed v ≤ quickSpeed u :=
  smoothTransition.monotone (by nlinarith [sq_abs u, sq_abs v, abs_nonneg u])

private theorem intervalIntegrable_quickSpeed (a b : ℝ) :
    IntervalIntegrable quickSpeed volume a b :=
  contDiff_quickSpeed.continuous.intervalIntegrable a b

/-- The integral of the speed in the middle. -/
private theorem integral_quickSpeed {t : ℝ} (h : |t| ≤ 7 / 10) : ∫ u in 0..t, quickSpeed u = t := by
  have h1 : ∀ u ∈ uIcc 0 t, quickSpeed u = 1 := fun u hu =>
    quickSpeed_eq_one ((by simpa using abs_sub_left_of_mem_uIcc hu : |u| ≤ |t|).trans h)
  rw [intervalIntegral.integral_congr h1]
  simp

/-- The integral up to the time one. -/
private theorem integral_quickSpeed_mem : ∫ u in 0..1, quickSpeed u ∈ Icc (7 / 10 : ℝ) 1 := by
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quickSpeed 0 (7 / 10)) (intervalIntegrable_quickSpeed _ 1),
      integral_quickSpeed (by norm_num [abs_of_pos])]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by norm_num) fun u _ =>
      smoothTransition.nonneg _)
  · refine (intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_quickSpeed 0 1)
      intervalIntegrable_const fun u _ => smoothTransition.le_one _).trans_eq ?_
    simp

private theorem hasDerivAt_quickAngle (t : ℝ) :
    HasDerivAt quickAngle (π * quickSpeed t / ∫ u in 0..1, quickSpeed u) t :=
  ((intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_quickSpeed 0 t)
    (contDiff_quickSpeed.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_quickSpeed.continuous.continuousAt).const_mul π).div_const _

theorem contDiff_quickAngle : ContDiff ℝ ∞ quickAngle := by
  have h1 : deriv quickAngle = fun t => π * quickSpeed t / ∫ u in 0..1, quickSpeed u :=
    funext fun t => (hasDerivAt_quickAngle t).deriv
  rw [contDiff_infty_iff_deriv, h1]
  exact ⟨fun t => (hasDerivAt_quickAngle t).differentiableAt,
    (contDiff_const.mul contDiff_quickSpeed).div_const _⟩

theorem quickAngle_neg (t : ℝ) : quickAngle (-t) = -quickAngle t := by
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := t) quickSpeed
  have h2 : ∀ u, quickSpeed (-u) = quickSpeed u := fun u => by rw [quickSpeed, neg_sq, quickSpeed]
  simp only [h2, neg_zero] at h1
  have h3 : ∫ u in 0..-t, quickSpeed u = -∫ u in 0..t, quickSpeed u := by
    rw [intervalIntegral.integral_symm, h1]
  change π * (∫ u in 0..-t, quickSpeed u) / _ = -(π * (∫ u in 0..t, quickSpeed u) / _)
  rw [h3]
  ring

theorem quickAngle_zero : quickAngle 0 = 0 := by
  simpa [self_eq_neg] using quickAngle_neg 0

theorem quickAngle_eq_pi {t : ℝ} (h : 1 ≤ t) : quickAngle t = π := by
  have h0 : 0 < ∫ u in 0..1, quickSpeed u := by linarith [integral_quickSpeed_mem.1]
  have h1 : ∫ u in 1..t, quickSpeed u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => quickSpeed_eq_zero (by
      rw [uIcc_of_le h] at hu
      exact hu.1.trans (le_abs_self u))]
    simp
  change π * (∫ u in 0..t, quickSpeed u) / (∫ u in 0..1, quickSpeed u) = π
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_quickSpeed 0 1)
    (intervalIntegrable_quickSpeed 1 t), h1, add_zero, mul_div_assoc, div_self h0.ne', mul_one]

theorem deriv_quickAngle_nonneg (t : ℝ) : 0 ≤ deriv quickAngle t := by
  have h0 : 0 < ∫ u in 0..1, quickSpeed u := by linarith [integral_quickSpeed_mem.1]
  rw [(hasDerivAt_quickAngle t).deriv]
  exact div_nonneg (mul_nonneg pi_pos.le (smoothTransition.nonneg _)) h0.le

/-- **The angle is ahead of the time.** -/
theorem lt_quickAngle {t : ℝ} (h : t ∈ Ioc (0 : ℝ) 1) : t < quickAngle t := by
  set c := ∫ u in 0..1, quickSpeed u
  have h0 : 0 < c := by linarith [integral_quickSpeed_mem.1]
  have h1 : t * c ≤ ∫ u in 0..t, quickSpeed u := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) quickSpeed t
    rw [mul_zero, mul_one, smul_eq_mul] at h2
    rw [← h2]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_quickSpeed 0 1) ((contDiff_quickSpeed.continuous.comp
        (continuous_const_mul t)).intervalIntegrable 0 1) fun u hu => quickSpeed_anti ?_) h.1.le
    rw [abs_mul, abs_of_pos h.1]
    exact mul_le_of_le_one_left (abs_nonneg u) h.2
  change t < π * (∫ u in 0..t, quickSpeed u) / c
  rw [lt_div_iff₀ h0]
  nlinarith [pi_gt_three, mul_pos h.1 h0]

/-- The angle is concave for positive times. -/
theorem mul_deriv_quickAngle_le {t : ℝ} (h : 0 ≤ t) : t * deriv quickAngle t ≤ quickAngle t := by
  have h0 : 0 < ∫ u in 0..1, quickSpeed u := by linarith [integral_quickSpeed_mem.1]
  have h1 : t * quickSpeed t ≤ ∫ u in 0..t, quickSpeed u := by
    refine le_of_eq_of_le (by simp) (intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := quickSpeed t)) (intervalIntegrable_quickSpeed 0 t) fun u hu =>
        quickSpeed_anti ?_)
    rw [abs_of_nonneg hu.1, abs_of_nonneg h]
    exact hu.2
  rw [(hasDerivAt_quickAngle t).deriv, mul_div_assoc', mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 pi_pos.le) h0.le

theorem quickAngle_lt_pi {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : quickAngle t < π := by
  set c := ∫ u in 0..1, quickSpeed u
  have h0 : 0 < c := by linarith [integral_quickSpeed_mem.1]
  have h1 : 0 < ∫ u in t..1, quickSpeed u := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_quickSpeed t 1) (fun u hu => quickSpeed_pos (abs_lt.2
      ⟨by linarith [hu.1, h.1], hu.2⟩)) h.2
  have h2 := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_quickSpeed 0 t)
    (intervalIntegrable_quickSpeed t 1)
  change π * (∫ u in 0..t, quickSpeed u) / c < π
  rw [div_lt_iff₀ h0]
  exact mul_lt_mul_of_pos_left (by linarith) pi_pos

theorem quickAngle_pos {t : ℝ} (h : 0 < t) : 0 < quickAngle t := by
  rcases le_total t 1 with h1 | h1
  · exact h.trans (lt_quickAngle ⟨h, h1⟩)
  · rw [quickAngle_eq_pi h1]
    exact pi_pos

theorem abs_quickAngle_le (t : ℝ) : |quickAngle t| ≤ π := by
  have h1 : ∀ t, 0 ≤ t → |quickAngle t| ≤ π := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [quickAngle_zero, abs_zero]
      exact pi_pos.le
    · rw [abs_of_pos (quickAngle_pos ht)]
      rcases le_or_gt 1 t with h1 | h1
      · exact (quickAngle_eq_pi h1).le
      · exact (quickAngle_lt_pi ⟨ht, h1⟩).le
  rcases le_total 0 t with h2 | h2
  · exact h1 t h2
  · have h3 := h1 (-t) (neg_nonneg.2 h2)
    rwa [quickAngle_neg, abs_neg] at h3

/-- **The angle is linear in the middle.** -/
theorem exists_quickAngle_eq_mul :
    ∃ c ∈ Ioo (3 : ℝ) 5, ∀ t, |t| ≤ 7 / 10 → quickAngle t = c * t := by
  obtain ⟨h1, h2⟩ := integral_quickSpeed_mem
  set c := ∫ u in 0..1, quickSpeed u
  have h0 : 0 < c := by linarith
  refine ⟨π / c, ⟨(lt_div_iff₀ h0).2 (by linarith [pi_gt_three]), (div_lt_iff₀ h0).2
    (by linarith [pi_lt_d2])⟩, fun t ht => ?_⟩
  change π * (∫ u in 0..t, quickSpeed u) / c = _
  rw [integral_quickSpeed ht]
  ring

/-- **The angle is faster than the time** up to some time, and slower afterwards. -/
theorem exists_lt_deriv_quickAngle : ∃ a ∈ Ioo (0 : ℝ) 1,
    (∀ t, |t| < a → 1 < deriv quickAngle t) ∧ ∀ t, a < |t| → deriv quickAngle t < 1 := by
  obtain ⟨h1, h2⟩ := integral_quickSpeed_mem
  set c := ∫ u in 0..1, quickSpeed u
  have h0 : 0 < c := by linarith
  have hd : ∀ t, deriv quickAngle t = π * quickSpeed t / c := fun t =>
    (hasDerivAt_quickAngle t).deriv
  have h3 : c / π ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one pi_pos).2
    (by linarith [pi_gt_three])⟩
  obtain ⟨a, ha, hac⟩ := intermediate_value_Icc' zero_le_one
    contDiff_quickSpeed.continuous.continuousOn
    (show c / π ∈ Icc (quickSpeed 1) (quickSpeed 0) by
      rw [quickSpeed_eq_zero (by simp), quickSpeed_eq_one (by norm_num)]
      exact ⟨h3.1.le, h3.2.le⟩)
  have ha0 : 0 < a := ha.1.lt_of_ne fun h => by
    rw [← h, quickSpeed_eq_one (by norm_num)] at hac
    exact h3.2.ne hac.symm
  have ha1 : a < 1 := ha.2.lt_of_ne fun h => by
    rw [h, quickSpeed_eq_zero (by simp)] at hac
    exact h3.1.ne hac
  have hlt : ∀ {u v : ℝ}, |u| < |v| → quickSpeed u = c / π ∨ quickSpeed v = c / π →
      quickSpeed v < quickSpeed u := fun {u v} huv h => by
    have h4 : 2 - 2 * v ^ 2 < 2 - 2 * u ^ 2 := by linarith [sq_lt_sq.2 huv]
    rcases le_or_gt (2 - 2 * v ^ 2) 0 with h5 | h5
    · have h6 : quickSpeed v = 0 := smoothTransition.zero_of_nonpos h5
      rw [h6] at h ⊢
      exact (h.resolve_right h3.1.ne).symm ▸ h3.1
    rcases le_or_gt 1 (2 - 2 * u ^ 2) with h6 | h6
    · have h7 : quickSpeed u = 1 := smoothTransition.one_of_one_le h6
      rw [h7] at h ⊢
      exact (h.resolve_left h3.2.ne') ▸ h3.2
    · exact smoothTransition_lt_of_lt h5.le h6.le h4
  refine ⟨a, ⟨ha0, ha1⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have h4 := hlt (u := t) (v := a) (by rwa [abs_of_pos ha0]) (.inr hac)
    rw [hac, div_lt_iff₀ pi_pos] at h4
    rw [hd, lt_div_iff₀ h0]
    linarith
  · have h4 := hlt (u := a) (v := t) (by rwa [abs_of_pos ha0]) (.inl hac)
    rw [hac, lt_div_iff₀ pi_pos] at h4
    rw [hd, div_lt_iff₀ h0]
    linarith

end FurtherProofs.PropertyP
