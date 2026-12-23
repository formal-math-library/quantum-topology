/-
A function on the plane which undoes the winding across a band.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.SideLift
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Plugs

The map across a band of a surface winds once around the circle.  On the product of the band and a
line the winding is undone near one point of the line by a function on the plane with two simple
zeros of opposite signs.

## Main definitions

* `FurtherProofs.PropertyP.IsPlug U`: the functions.

## Main results

* `FurtherProofs.PropertyP.exists_isPlug`: there are plugs.
-/

open scoped ContDiff ComplexConjugate Topology
open Complex Filter
open Canon.Band (phase step contDiff_phase contDiff_step step_eq_half_iff
  phase_eq_exp_pi_iff phase_of_notMem_Icc)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function on the plane which is one far out and has two simple zeros of opposite signs.
Between the zeros it undoes the winding of the map across a band. -/
structure IsPlug (U : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ U
  eq_one (z : ℂ) : 3 ≤ ‖z‖ → U z = 1
  eq_zero_iff (z : ℂ) : U z = 0 ↔ z = I ∨ z = -I
  eventually_pos : ∀ᶠ z in 𝓝 I, U z = 2 * I * conj (z - I)
  eventually_neg : ∀ᶠ z in 𝓝 (-I), U z = 2 * I * (z + I)
  exists_log : ∃ h : ℂ → ℂ, ContDiff ℝ ∞ h ∧ (∀ z, 3 ≤ |z.re| → h z = 0) ∧
    ∀ z, |z.im| < 1 / 2 → phase z.re * U z = exp (h z)

/-- Half of a plug, in coordinates around one of its zeros. -/
private theorem exists_halfPlug : ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ (∀ w, F w = 0 ↔ w = 0) ∧
    (∀ᶠ w in 𝓝 0, F w = 2 * I * conj w) ∧ (∀ w, w.im ≤ -(1 / 2) → F w = conj (phase w.re : ℂ)) ∧
      ∀ w, 1 / 2 < |w.re| ∨ 1 / 2 ≤ w.im → F w = 1 := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hβ : ∀ w : ℂ, 1 / 2 ≤ |w.re| ∨ 1 / 2 ≤ |w.im| → β w = 0 := fun w hw =>
    β.zero_of_le_dist (by
      rw [dist_zero_right]
      exact hw.elim (fun h => h.trans (abs_re_le_norm w)) fun h => h.trans (abs_im_le_norm w))
  have hstep0 : ∀ s ≤ -(1 / 2 : ℝ), step s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hstep1 : ∀ s ≥ (1 / 2 : ℝ), step s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hmono : Monotone step := fun s t hst => Real.smoothTransition.monotone (by linarith)
  have hhalf := step_eq_half_iff.2 rfl
  have hsign : ∀ x, x * (phase x : ℂ).im ≤ 0 := fun x => by
    have h1 : (phase x : ℂ).im = Real.sin (2 * Real.pi * step x) := by
      rw [phase, Circle.coe_exp, exp_ofReal_mul_I_im]
    have h2 : 0 ≤ step x := Real.smoothTransition.nonneg _
    have h3 : step x ≤ 1 := Real.smoothTransition.le_one _
    have h4 := Real.pi_pos
    rw [h1]
    rcases le_total 0 x with h5 | h5
    · rw [← Real.sin_sub_two_pi]
      exact mul_nonpos_of_nonneg_of_nonpos h5 (Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (by nlinarith) (by nlinarith [hmono h5]))
    · exact mul_nonpos_of_nonpos_of_nonneg h5 (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by nlinarith [hmono h5]))
  refine ⟨fun w => (1 - β w) * (step w.im + (1 - step w.im) * conj (phase w.re : ℂ)) +
    β w * (2 * I * conj w), ?_, fun w => ⟨fun h => ?_, ?_⟩, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun w : ℂ => step w.im := contDiff_step.comp imCLM.contDiff
    have h2 : ContDiff ℝ ∞ fun w : ℂ => (phase w.re : ℂ) := contDiff_phase.comp reCLM.contDiff
    have h3 : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun w => (f w : ℂ) := fun hf =>
      ofRealCLM.contDiff.comp hf
    have h4 : ∀ {f : ℂ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun w => conj (f w) := fun hf =>
      conjCLE.contDiff.comp hf
    exact ((contDiff_const.sub (h3 β.contDiff)).mul ((h3 h1).add ((contDiff_const.sub (h3 h1)).mul
      (h4 h2)))).add ((h3 β.contDiff).mul (contDiff_const.mul (h4 contDiff_id)))
  · have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    have ht0 := β.nonneg (x := w)
    have ht1 := β.le_one (x := w)
    have hb0 : 0 ≤ step w.im := Real.smoothTransition.nonneg _
    have hb1 : step w.im ≤ 1 := Real.smoothTransition.le_one _
    by_cases hx : w.re = 0
    · rw [hx, phase_eq_exp_pi_iff.2 rfl] at hre
      simp at hre
      have h1 : 0 ≤ w.im * (2 * step w.im - 1) := by
        rcases le_total 0 w.im with h2 | h2
        · exact mul_nonneg h2 (by linarith [hmono h2])
        · exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith [hmono h2])
      have h2 : (1 - β w) * (w.im * (2 * step w.im - 1)) + 2 * (β w * w.im ^ 2) = 0 := by
        linear_combination w.im * hre
      have h3 : β w * w.im ^ 2 = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 ht1) h1]
      have h4 : w.im = 0 := by
        by_contra h4
        rw [(mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 h4)] at hre
        exact h4 (step_eq_half_iff.1 (by linarith))
      exact Complex.ext hx h4
    · exfalso
      have h1 : (1 - β w) * (1 - step w.im) * -(w.re * (phase w.re : ℂ).im) +
          2 * (β w * w.re ^ 2) = 0 := by linear_combination w.re * him
      have h2 : 0 ≤ (1 - β w) * (1 - step w.im) * -(w.re * (phase w.re : ℂ).im) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [hsign w.re])
      have h3 : β w * w.re ^ 2 = 0 := by nlinarith
      rw [(mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 hx)] at hre him
      rcases mul_eq_zero.1 (show (1 - step w.im) * (phase w.re : ℂ).im = 0 by linarith) with h4 | h4
      · rw [h4] at hre
        linarith
      have h5 := Circle.normSq_coe (phase w.re)
      rw [normSq_apply, h4, mul_zero, add_zero, mul_self_eq_one_iff] at h5
      rcases h5 with h5 | h5
      · rw [h5] at hre
        linarith
      · exact hx (phase_eq_exp_pi_iff.1 (Circle.ext (Complex.ext (by simp [h5]) (by simp [h4]))))
  · rintro rfl
    have h1 := phase_eq_exp_pi_iff.2 (rfl : (0 : ℝ) = 0)
    simp [h1, hhalf]
    norm_num
  · filter_upwards [β.eventuallyEq_one] with w hw
    simp [hw]
  · simp [hβ w (Or.inr (by rw [abs_of_nonpos] <;> linarith)), hstep0 w.im hw]
  · rcases hw with hw | hw
    · simp [hβ w (Or.inl hw.le), phase_of_notMem_Icc fun h => hw.not_ge (abs_le.2 h)]
    · simp [hβ w (Or.inr (hw.trans (le_abs_self _))), hstep1 w.im hw]

/-- **There are plugs.** -/
theorem exists_isPlug : ∃ U, IsPlug U := by
  obtain ⟨F, hF, h0, hI, hlow, hfar⟩ := exists_halfPlug
  have hmid : ∀ z : ℂ, |z.im| ≤ 1 / 2 → F ⟨z.re, |z.im| - 1⟩ = conj (phase z.re : ℂ) :=
    fun z hz => hlow _ (by simp only; linarith)
  have hmk : ∀ z : ℂ, (⟨z.re, |z.im| - 1⟩ : ℂ) = z.re + ((|z.im| - 1 : ℝ) : ℂ) * I := fun z => by
    rw [← mk_eq_add_mul_I]
  have hlim : ∀ a : ℂ, a.re = 0 → |a.im| = 1 →
      Tendsto (fun z : ℂ => (⟨z.re, |z.im| - 1⟩ : ℂ)) (𝓝 a) (𝓝 0) := fun a h1 h2 => by
    have h3 : Continuous fun z : ℂ => (z.re : ℂ) + ((|z.im| - 1 : ℝ) : ℂ) * I := by fun_prop
    simp only [hmk]
    exact h3.tendsto' _ _ (by simp [h1, h2])
  refine ⟨fun z => F ⟨z.re, |z.im| - 1⟩, contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz =>
    hfar _ ?_, fun z => ?_, ?_, ?_, 0, contDiff_const, fun _ _ => rfl, fun z hz => ?_⟩
  · by_cases hz : z.im = 0
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun z : ℂ => conj (phase z.re : ℂ))
        (conjCLE.contDiff.comp (contDiff_phase.comp reCLM.contDiff)).contDiffAt ?_
      filter_upwards [(continuous_im.abs.tendsto' z 0 (by simp [hz])).eventually_lt_const
        (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw using hmid w hw.le
    · simp only [hmk]
      refine hF.contDiffAt.comp z ((ofRealCLM.contDiff.comp reCLM.contDiff).contDiffAt.add
        (ContDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp z (ContDiffAt.sub
          ((contDiffAt_norm ℝ hz).comp z imCLM.contDiff.contDiffAt) contDiffAt_const))
            contDiffAt_const))
  · by_contra! h
    simp only at h
    linarith [norm_le_abs_re_add_abs_im z, h.1, h.2]
  · rw [h0, Complex.ext_iff, Complex.ext_iff, Complex.ext_iff]
    simp [sub_eq_zero, abs_eq, ← and_or_left]
  · filter_upwards [(hlim I rfl (by simp)).eventually hI,
      continuous_im.continuousAt.eventually (lt_mem_nhds (show 0 < I.im by simp))] with z h1 h2
    rw [h1, abs_of_pos h2]
    congr 2
    apply Complex.ext <;> simp
  · filter_upwards [(hlim (-I) (by simp) (by simp)).eventually hI,
      continuous_im.continuousAt.eventually (gt_mem_nhds (show (-I).im < 0 by simp))] with z h1 h2
    rw [h1, abs_of_neg h2]
    congr 1
    apply Complex.ext <;> simp
    ring
  · rw [hmid z hz.le, mul_conj, Circle.normSq_coe]
    simp

end FurtherProofs.PropertyP
