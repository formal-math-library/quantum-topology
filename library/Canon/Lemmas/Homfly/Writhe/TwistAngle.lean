/-
A smooth angle advancing by one turn where a coordinate runs through an interval.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The angle of a twist along a closed curve

If the coordinate `X` runs from `-3` to `3` over an interval shorter than a period, an angle that
makes one smooth turn where `X` passes `[-1, 1]` extends to a smooth angle advancing by one turn
over each period.

## Main results

* `Homfly.Writhe.exists_twistAngle`: the angle.
-/

noncomputable section

namespace Homfly.Writhe

open Set Filter
open scoped ContDiff Topology

/-- A smooth angle that is `2π σ((X u + 1) / 2)` on the interval `[a, b]`, a full number of turns
off its translates, and advances by one turn over a period. -/
theorem exists_twistAngle {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) (ha3 : X a = -3) (hb3 : X b = 3) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ u, A (u + 1) = A u + 2 * Real.pi) ∧
      ∀ u, ∃ m : ℤ, ((u + (m : ℝ) ∈ Icc a b ∧ ∃ k : ℤ,
          A u = 2 * Real.pi * Real.smoothTransition ((X (u + m) + 1) / 2) + k * (2 * Real.pi)) ∨
        ((∀ m' : ℤ, u + (m' : ℝ) ∉ Icc a b) ∧ ∃ k : ℤ, A u = k * (2 * Real.pi))) := by
  set F : ℝ → ℝ := fun u => 2 * Real.pi * Real.smoothTransition ((X u + 1) / 2) with hF
  have hFc : ContDiff ℝ ∞ F :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp ((hX.add contDiff_const).div_const _))
  have hF0 : ∀ᶠ u in 𝓝 a, F u = 0 := by
    filter_upwards [hX.continuous.continuousAt.eventually_lt_const
      (show X a < -1 by rw [ha3]; norm_num)] with u hu
    simp [hF, Real.smoothTransition.zero_of_nonpos (show (X u + 1) / 2 ≤ 0 by linarith)]
  have hF1 : ∀ᶠ u in 𝓝 b, F u = 2 * Real.pi := by
    filter_upwards [hX.continuous.continuousAt.eventually_const_lt
      (show 1 < X b by rw [hb3]; norm_num)] with u hu
    simp [hF, Real.smoothTransition.one_of_one_le (show 1 ≤ (X u + 1) / 2 by linarith)]
  set g : ℝ → ℝ := fun u => if u < a then 0 else if b < u then 2 * Real.pi else F u with hg
  have hgc : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro u
    rcases lt_trichotomy u a with hu | hu | hu
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hu] with w hw
      simp [hg, if_pos (mem_Iio.1 hw)]
    · subst hu
      refine hFc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hF0, Iio_mem_nhds hab] with w hw hwb
      simp only [hg]
      rw [if_neg (show ¬b < w from not_lt.2 (le_of_lt (mem_Iio.1 hwb)))]
      split_ifs
      · exact hw.symm
      · rfl
    rcases lt_trichotomy u b with hu' | hu' | hu'
    · refine hFc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu hu'] with w hw
      simp [hg, if_neg (not_lt.2 hw.1.le), if_neg (not_lt.2 hw.2.le)]
    · subst hu'
      refine hFc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hF1, Ioi_mem_nhds hab] with w hw hwa
      simp only [hg]
      rw [if_neg (show ¬w < a from not_lt.2 (le_of_lt (mem_Ioi.1 hwa)))]
      split_ifs
      · exact hw.symm
      · rfl
    · refine (contDiffAt_const (c := 2 * Real.pi)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu'] with w hw
      simp [hg, if_pos (mem_Ioi.1 hw), if_neg (show ¬w < a from by linarith [mem_Ioi.1 hw])]
  set m₀ : ℝ := (a + b) / 2 with hm₀
  refine ⟨fun u => g (u - round (u - m₀)) + round (u - m₀) * (2 * Real.pi), ?_, fun u => ?_,
    fun u => ?_⟩
  · refine Skein.contDiff_glue_round (c := fun u => u - m₀)
      (f := fun k u => g (u - k) + k * (2 * Real.pi)) (continuous_id.sub continuous_const)
      (fun k => (hgc.comp (contDiff_id.sub contDiff_const)).add contDiff_const) fun k y hy => ?_
    have hy' : y - k = m₀ + 1 / 2 := by linarith
    filter_upwards [Ioo_mem_nhds (show b + k < y by linarith)
      (show y < a + 1 + k by linarith)] with w hw
    have e1 : g (w - k) = 2 * Real.pi := by
      simp only [hg]
      rw [if_neg (by linarith [hw.1]), if_pos (by linarith [hw.1])]
    have e2 : g (w - ((k + 1 : ℤ) : ℝ)) = 0 := by
      simp only [hg]
      rw [if_pos (by push_cast; linarith [hw.2])]
    rw [e1, e2]
    push_cast
    ring
  · have : round (u + 1 - m₀) = round (u - m₀) + 1 := by
      rw [show u + 1 - m₀ = u - m₀ + 1 by ring, round_add_one]
    simp only [this]
    push_cast
    ring_nf
  · set k := round (u - m₀) with hk
    have hw := abs_le.1 (abs_sub_round (u - m₀))
    rw [← hk] at hw
    refine ⟨-k, ?_⟩
    simp only [← hk]
    by_cases hin : u - k ∈ Icc a b
    · refine Or.inl ⟨by simpa [← sub_eq_add_neg] using hin, k, ?_⟩
      simp [hg, if_neg (not_lt.2 hin.1), if_neg (not_lt.2 hin.2), hF, ← sub_eq_add_neg]
    · refine Or.inr ⟨fun m' hm' => hin ?_, ?_⟩
      · have h1 : (-1 : ℝ) < m' + k := by linarith [hm'.1, hw.2]
        have h2 : ((m' : ℝ) + k) < 1 := by linarith [hm'.2, hw.1]
        have : m' + k = 0 := by
          have : -1 < m' + k := by exact_mod_cast h1
          have : m' + k < 1 := by exact_mod_cast h2
          omega
        have e : (m' : ℝ) = -k := by exact_mod_cast (by omega : m' = -k)
        rwa [e, ← sub_eq_add_neg] at hm'
      · rw [mem_Icc, not_and_or, not_le, not_le] at hin
        rcases hin with h | h
        · exact ⟨k, by simp [hg, if_pos h]⟩
        · refine ⟨k + 1, ?_⟩
          simp [hg, if_neg (show ¬u - k < a from by linarith), if_pos h]
          ring

end Homfly.Writhe
