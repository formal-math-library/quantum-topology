/-
A smooth function that is constant for a while.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth function that is constant for a while

## Main statements

* `FurtherTheorems.FramedCurves.exists_flat`
-/

open Set
open scoped ContDiff

namespace FurtherTheorems

/-- A smooth function that stays at the value `t` for a while. -/
theorem exists_flat {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ h ≤ 0, θ h ≤ 0) ∧ (∀ h ≥ 1, 1 ≤ θ h) ∧ (∀ h ≤ t, θ h ≤ t) ∧ (∀ h ≥ t, t ≤ θ h) ∧
    (∀ h, 0 ≤ deriv θ h) ∧ (∀ h, deriv θ h = 0 → θ h = t) ∧
    ∃ δ > 0, δ ≤ t / 2 ∧ δ ≤ (1 - t) / 2 ∧ ∀ h ∈ Ioo (t - δ) (t + δ), θ h = t := by
  obtain ⟨h0, h1⟩ := ht
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  set δ := min t (1 - t) / 2
  have hδ : 0 < δ := half_pos (lt_min h0 (sub_pos.2 h1))
  have hδ1 : 2 * δ ≤ t := by simp only [δ]; linarith [min_le_left t (1 - t)]
  have hδ2 : 2 * δ ≤ 1 - t := by simp only [δ]; linarith [min_le_right t (1 - t)]
  let z : ℝ → ℝ := fun h => ((h - t) ^ 2 - δ ^ 2) / (3 * δ ^ 2)
  have hz : ContDiff ℝ ∞ z := by fun_prop
  let θ : ℝ → ℝ := fun h => t + (h - t) * s (z h)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add ((contDiff_id.sub contDiff_const).mul (hs.comp hz))
  have hfar : ∀ h, 2 * δ ≤ |h - t| → θ h = h := fun h hh => by
    have h2 : (2 * δ) ^ 2 ≤ (h - t) ^ 2 := by
      rw [← sq_abs (h - t)]
      exact pow_le_pow_left₀ (by linarith) hh 2
    have h3 : s (z h) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    simp [θ, h3]
  have hs0 : ∀ x, 0 ≤ s x := Real.smoothTransition.nonneg
  have hs' : ∀ x, 0 ≤ deriv s x := fun x => Real.smoothTransition.monotone.deriv_nonneg
  have hd : ∀ h, deriv θ h = s (z h) + (h - t) ^ 2 * (2 / (3 * δ ^ 2)) * deriv s (z h) :=
    fun h => by
    have hz' : HasDerivAt z (2 * (h - t) / (3 * δ ^ 2)) h := by
      have := ((((hasDerivAt_id h).sub_const t).pow 2).sub_const (δ ^ 2)).div_const (3 * δ ^ 2)
      simpa using this
    have h3 := ((hs.differentiable (by simp) (z h)).hasDerivAt).comp h hz'
    have h4 := (((hasDerivAt_id h).sub_const t).mul h3).const_add t
    have h5 : deriv θ h = _ := h4.deriv
    rw [h5]
    simp only [id, Function.comp_apply]
    ring
  refine ⟨θ, hθ, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_, fun h hh => ?_, fun h =>
    ?_, fun h hh => ?_,
    δ, hδ, by linarith, by linarith, fun h hh => ?_⟩
  · rw [hfar h (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))]
    exact hh
  · rw [hfar h (le_trans (by linarith) (le_abs_self _))]
    exact hh
  · have := mul_nonneg (sub_nonneg.2 hh) (hs0 (z h))
    simp only [θ]
    linarith
  · have := mul_nonneg (sub_nonneg.2 hh) (hs0 (z h))
    simp only [θ]
    linarith
  · rw [hd]
    have := hs0 (z h)
    have := hs' (z h)
    positivity
  · rw [hd] at hh
    have h2 : 0 ≤ (h - t) ^ 2 * (2 / (3 * δ ^ 2)) * deriv s (z h) := by
      have := hs' (z h)
      positivity
    have h3 : s (z h) = 0 := le_antisymm (by linarith) (hs0 _)
    simp [θ, h3]
  · have h2 : s (z h) = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [hh.1, hh.2]) (by positivity))
    simp [θ, h2]

end FurtherTheorems
