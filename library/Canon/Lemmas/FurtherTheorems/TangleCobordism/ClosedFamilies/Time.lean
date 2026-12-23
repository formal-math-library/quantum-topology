/-
Changes of time that rest before the beginning and after the end.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of time that rest at the ends

A part of a movie that rests near its two ends can be run such that it rests at all times before the
beginning and after the end.

## Main results

* `FurtherTheorems.TangleCobordism.exists_restTime`
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleCobordism

/-- A smooth function that leads from `r` to `t` and rests before the time `0` and after the time
`1`.  In between it is affine, except at times where it and the affine function are near an end. -/
theorem exists_restTime {r t δ : ℝ} (hrt : r < t) (hδ : 0 < δ) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    θ 0 = r ∧ θ 1 = t ∧ (∀ u, θ u ∈ Icc r t) ∧ ∀ u ∈ Icc (0 : ℝ) 1, θ u = r + (t - r) * u ∨
      (θ u < r + δ ∧ r + (t - r) * u < r + δ) ∨ (t - δ < θ u ∧ t - δ < r + (t - r) * u) := by
  have h0 : 0 < t - r := sub_pos.2 hrt
  set ε := min (1 / 2) (δ / (2 * (t - r))) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : (t - r) * ε < δ := by
    have h1 : ε ≤ δ / (2 * (t - r)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set σ := Real.smoothTransition with hσ
  set w : ℝ → ℝ := fun u => u * σ (u / ε) + (1 - u) * (1 - σ ((1 - u) / ε)) with hw
  have hl : ∀ u ≤ 1 / 2, w u = u * σ (u / ε) := fun u hu => by
    simp only [hw]
    rw [show σ ((1 - u) / ε) = 1 from
      Real.smoothTransition.one_of_one_le ((one_le_div hε0).2 (by linarith))]
    ring
  have hr : ∀ u ≥ 1 / 2, w u = 1 - (1 - u) * σ ((1 - u) / ε) := fun u hu => by
    simp only [hw]
    rw [show σ (u / ε) = 1 from
      Real.smoothTransition.one_of_one_le ((one_le_div hε0).2 (by linarith))]
    ring
  have hs : ∀ u, 0 ≤ u * σ (u / ε) ∧ (0 ≤ u → u * σ (u / ε) ≤ u) ∧
      (ε ≤ u → u * σ (u / ε) = u) := fun u => by
    refine ⟨?_, fun hu => mul_le_of_le_one_right hu (Real.smoothTransition.le_one _), fun hu => ?_⟩
    · rcases le_total 0 u with hu | hu
      · exact mul_nonneg hu (Real.smoothTransition.nonneg _)
      · rw [show σ (u / ε) = 0 from Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg hu hε0.le), mul_zero]
    · rw [show σ (u / ε) = 1 from Real.smoothTransition.one_of_one_le ((one_le_div hε0).2 hu),
        mul_one]
  have hle : ∀ u ≤ 1 / 2, u * σ (u / ε) ≤ 1 / 2 := fun u hu => by
    rcases le_total 0 u with h1 | h1
    · exact ((hs u).2.1 h1).trans hu
    · rw [show σ (u / ε) = 0 from Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg h1 hε0.le), mul_zero]
      norm_num
  have hwI : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u => by
    rcases le_total u (1 / 2) with hu | hu
    · rw [hl u hu]
      exact ⟨(hs u).1, (hle u hu).trans (by norm_num)⟩
    · rw [hr u hu]
      have h1 := (hs (1 - u)).1
      have h2 := hle (1 - u) (by linarith)
      exact ⟨by linarith, by linarith⟩
  refine ⟨fun u => r + (t - r) * w u, ?_, ?_, ?_, fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · have hc : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    have h1 : ContDiff ℝ ∞ fun u : ℝ => σ (u / ε) := hc.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun u : ℝ => σ ((1 - u) / ε) := hc.comp (by fun_prop)
    exact contDiff_const.add (contDiff_const.mul ((contDiff_id.mul h1).add
      ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub h2))))
  · simp only
    rw [hl 0 (by norm_num)]
    ring
  · simp only
    rw [hr 1 (by norm_num)]
    ring
  · exact le_add_of_nonneg_right (mul_nonneg h0.le (hwI u).1)
  · have := mul_le_of_le_one_right h0.le (hwI u).2
    linarith
  · simp only
    rcases le_total u (1 / 2) with h1 | h1
    · rcases le_or_gt ε u with h2 | h2
      · left
        rw [hl u h1, (hs u).2.2 h2]
      · right; left
        have h3 := mul_lt_mul_of_pos_left h2 h0
        have h4 := mul_le_mul_of_nonneg_left ((hs u).2.1 hu.1) h0.le
        rw [hl u h1]
        exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt ε (1 - u) with h2 | h2
      · left
        rw [hr u h1, (hs (1 - u)).2.2 h2]
        ring
      · right; right
        have h3 := mul_lt_mul_of_pos_left h2 h0
        have h4 := mul_le_mul_of_nonneg_left ((hs (1 - u)).2.1 (sub_nonneg.2 hu.2)) h0.le
        rw [hr u h1]
        constructor
        · nlinarith
        · nlinarith

end FurtherTheorems.TangleCobordism
