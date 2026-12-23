/-
The time at which the smooth step of a family of links takes a given value.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The time of a value of the smooth step

The families of links that realise the Reidemeister moves run through a one-parameter family of
links along the smooth step `Knot.smoothStep (1 / 3) (2 / 3)` of the time.  That step takes every
value strictly between `0` and `1` at exactly one time, which lies strictly between `1/3` and
`2/3`.
-/

noncomputable section

namespace Knot

/-- The smooth step from the time `1/3` to the time `2/3` is strictly increasing between these
times. -/
theorem smoothStep_third_lt {a b : ℝ} (ha : 1 / 3 ≤ a) (hb : b ≤ 2 / 3) (hab : a < b) :
    smoothStep (1 / 3) (2 / 3) a < smoothStep (1 / 3) (2 / 3) b := by
  unfold smoothStep
  apply Real.smoothTransition_lt_of_lt
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by norm_num)]
    linarith
  · apply div_lt_div_of_pos_right _ (by norm_num)
    exact sub_lt_sub_right hab _

/-- The smooth step from the time `1/3` to the time `2/3` takes a value strictly between `0` and
`1` at exactly one time, and that time lies strictly between `0` and `1`. -/
theorem exists_smoothStep_third_eq_iff {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ t₀, 0 < t₀ ∧ t₀ < 1 ∧ ∀ t, smoothStep (1 / 3) (2 / 3) t = κ₀ ↔ t = t₀ := by
  obtain ⟨t₀, ht₀, hv⟩ : ∃ t₀ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
      smoothStep (1 / 3) (2 / 3) t₀ = κ₀ := by
    have h := intermediate_value_Icc (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
      (contDiff_smoothStep (1 / 3) (2 / 3)).continuous.continuousOn
    apply h
    rw [smoothStep_of_le (by norm_num) le_rfl, smoothStep_of_ge (by norm_num) le_rfl]
    exact ⟨h0.le, h1.le⟩
  refine ⟨t₀, lt_of_lt_of_le (by norm_num) ht₀.1, ht₀.2.trans_lt (by norm_num), fun t =>
      ⟨fun h => ?_, fun h => h ▸ hv⟩⟩
  have ht1 : 1 / 3 < t := by
    by_contra hle
    rw [not_lt] at hle
    rw [smoothStep_of_le (by norm_num) hle] at h
    exact h0.not_ge h.ge
  have ht2 : t < 2 / 3 := by
    by_contra hle
    rw [not_lt] at hle
    rw [smoothStep_of_ge (by norm_num) hle] at h
    exact h1.not_ge h.le
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · have := smoothStep_third_lt ht1.le ht₀.2 hlt
    linarith
  · exact heq
  · have := smoothStep_third_lt ht₀.1 ht2.le hgt
    linarith

end Knot
