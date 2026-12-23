/-
The angle along a curve of which a piece is replaced.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle

/-!
# Angles along a curve of which a piece is replaced

Two functions without zeros on the interval from `0` to `2π` differ on a smaller interval. There
they have continuous angles which agree at its beginning and differ by an integer at its end. Then
the second function has an angle which differs from a given angle of the first one by this integer
behind the smaller interval.

## Main results

* `IsAngleOn.exists_replaced`: the angle.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- **The angle along a curve of which a piece is replaced.** -/
theorem IsAngleOn.exists_replaced {w w' : ℝ → ℂ} {ϑ A A' : ℝ → ℝ} {τ₀ τ₁ : ℝ} {k : ℤ}
    (hϑ : IsAngleOn w ϑ (Ioo 0 (2 * π))) (h₀ : 0 < τ₀) (h₀₁ : τ₀ < τ₁) (h₁ : τ₁ < 2 * π)
    (hout : ∀ τ ∈ Ioo 0 (2 * π), τ ∉ Ioo τ₀ τ₁ → w' τ = w τ) (hA : IsAngleOn w A (Icc τ₀ τ₁))
    (hA' : IsAngleOn w' A' (Icc τ₀ τ₁)) (hA₀ : A' τ₀ = A τ₀) (hA₁ : A' τ₁ = A τ₁ + k) :
    ∃ (ϑ' : ℝ → ℝ) (K : ℤ), IsAngleOn w' ϑ' (Ioo 0 (2 * π)) ∧ (∀ τ ≤ τ₀, ϑ' τ = ϑ τ) ∧
      (∀ τ, τ₁ ≤ τ → ϑ' τ = ϑ τ + k) ∧ ∀ τ ∈ Icc τ₀ τ₁, ϑ' τ = A' τ + K := by
  set P : ℝ → ℝ := fun τ => max τ₀ (min τ τ₁) with hP
  have hPm : ∀ τ, P τ ∈ Icc τ₀ τ₁ := fun τ => ⟨le_max_left _ _, max_le h₀₁.le (min_le_right _ _)⟩
  have hP0 : ∀ τ ≤ τ₀, P τ = τ₀ := fun τ hτ => max_eq_left ((min_le_left _ _).trans hτ)
  have hP1 : ∀ τ, τ₁ ≤ τ → P τ = τ₁ := fun τ hτ => by
    simp only [hP, min_eq_right hτ, max_eq_right h₀₁.le]
  have hP2 : ∀ τ ∈ Icc τ₀ τ₁, P τ = τ := fun τ hτ => by
    simp only [hP, min_eq_left hτ.2, max_eq_right hτ.1]
  have hsub : Icc τ₀ τ₁ ⊆ Ioo 0 (2 * π) := fun τ hτ => ⟨h₀.trans_le hτ.1, hτ.2.trans_lt h₁⟩
  obtain ⟨K, hK⟩ := hA.exists_int (hϑ.mono hsub) isPreconnected_Icc
  have e0 : ∀ τ ≤ τ₀, ϑ τ + (A' (P τ) - A (P τ)) = ϑ τ := fun τ hτ => by
    rw [hP0 τ hτ, hA₀, sub_self, add_zero]
  have e1 : ∀ τ, τ₁ ≤ τ → ϑ τ + (A' (P τ) - A (P τ)) = ϑ τ + k := fun τ hτ => by
    rw [hP1 τ hτ, hA₁, add_sub_cancel_left]
  have e2 : ∀ τ ∈ Icc τ₀ τ₁, ϑ τ + (A' (P τ) - A (P τ)) = A' τ + K := fun τ hτ => by
    rw [hP2 τ hτ, hK τ hτ]
    ring
  refine ⟨fun τ => ϑ τ + (A' (P τ) - A (P τ)), K, ⟨hϑ.continuousOn.add ?_, fun τ hτ => ?_⟩, e0, e1,
    e2⟩
  · have h2 : Continuous P := by fun_prop
    exact (hA'.continuousOn.sub hA.continuousOn).comp h2.continuousOn fun τ _ => hPm τ
  · by_cases h2 : τ ∈ Ioo τ₀ τ₁
    · have h3 := Ioo_subset_Icc_self h2
      rw [e2 τ h3]
      exact isAngle_add_int (hA'.isAngle τ h3) K
    · rw [hout τ hτ h2]
      rcases le_or_gt τ τ₀ with h3 | h3
      · rw [e0 τ h3]
        exact hϑ.isAngle τ hτ
      · rw [e1 τ (not_lt.1 fun h4 => h2 ⟨h3, h4⟩)]
        exact isAngle_add_int (hϑ.isAngle τ hτ) k

end FurtherProofs.KuperbergFramed
