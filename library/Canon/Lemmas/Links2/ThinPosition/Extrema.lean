/-
The minima and maxima of the height of the wavy circle.
-/
import Canon.Lemmas.Links2.ThinPosition.Circles
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Extrema of the height of the wavy circle

## Main results

* `Published2.ThinPosition.isLocalMin_iff_of_deriv_deriv`: the second derivative test, in both
  directions.
* `Published2.ThinPosition.wave_extrema`: the values of the height of the wavy circle at its minima
  and maxima.
-/

namespace Published2.ThinPosition

/-- A function with a non-zero second derivative at a critical point has a minimum or a maximum
there, according to the sign. -/
theorem isLocalMin_iff_of_deriv_deriv {f : ℝ → ℝ} {a : ℝ} (h1 : deriv f a = 0)
    (h2 : deriv (deriv f) a ≠ 0) (hc : ContinuousAt f a) :
    (IsLocalMin f a ↔ 0 < deriv (deriv f) a) ∧ (IsLocalMax f a ↔ deriv (deriv f) a < 0) := by
  have key : ¬ (IsLocalMin f a ∧ IsLocalMax f a) := fun ⟨hm, hM⟩ => h2 (by
    have he : f =ᶠ[nhds a] fun _ => f a := by
      filter_upwards [hm, hM] with x h h'
      exact le_antisymm h' h
    rw [he.deriv.deriv_eq]
    simp)
  rcases h2.lt_or_gt with h | h
  · have hM := isLocalMax_of_deriv_deriv_neg h h1 hc
    exact ⟨⟨fun hm => (key ⟨hm, hM⟩).elim, fun h' => (lt_asymm h h').elim⟩, fun _ => h, fun _ => hM⟩
  · have hm := isLocalMin_of_deriv_deriv_pos h h1 hc
    exact ⟨⟨fun _ => h, fun _ => hm⟩, fun hM => (key ⟨hm, hM⟩).elim, fun h' => (lt_asymm h h').elim⟩

/-- The minima and maxima of the height of the wavy circle, with their values. -/
theorem wave_extrema (s : ℝ) :
    (IsLocalMin wave s → wave s = -237 / 13 ∨ wave s = 1) ∧
      (IsLocalMax wave s → wave s = 21 / 5 ∨ wave s = 15) := by
  have hc : ContinuousAt wave s := (hasDerivAt_wave s).continuousAt
  have key : deriv wave s = 0 → _ := fun h => cos_sin_of_deriv_wave_eq_zero h
  have h2 := (hasDerivAt_deriv_wave s).deriv
  constructor
  · intro hm
    have h1 := hm.deriv_eq_zero
    rcases key h1 with h | h | h | h
    · left
      rw [wave, h.1, h.2]
      norm_num
    · rw [h.1, h.2] at h2
      have h3 := (isLocalMin_iff_of_deriv_deriv h1 (by rw [h2]; norm_num) hc).1.1 hm
      rw [h2] at h3
      norm_num at h3
    · right
      rw [wave, h.1, h.2]
      norm_num
    · rw [h.1, h.2] at h2
      have h3 := (isLocalMin_iff_of_deriv_deriv h1 (by rw [h2]; norm_num) hc).1.1 hm
      rw [h2] at h3
      norm_num at h3
  · intro hm
    have h1 := hm.deriv_eq_zero
    rcases key h1 with h | h | h | h
    · rw [h.1, h.2] at h2
      have h3 := (isLocalMin_iff_of_deriv_deriv h1 (by rw [h2]; norm_num) hc).2.1 hm
      rw [h2] at h3
      norm_num at h3
    · left
      rw [wave, h.1, h.2]
      norm_num
    · rw [h.1, h.2] at h2
      have h3 := (isLocalMin_iff_of_deriv_deriv h1 (by rw [h2]; norm_num) hc).2.1 hm
      rw [h2] at h3
      norm_num at h3
    · right
      rw [wave, h.1, h.2]
      norm_num

end Published2.ThinPosition
