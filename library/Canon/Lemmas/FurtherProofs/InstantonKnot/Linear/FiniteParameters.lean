/-
Finitely many parameters and conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionOperator

/-!
# Finitely many parameters and conditions

* `FurtherProofs.InstantonKnot.isFredholm_of_fst_comp_inr`: finitely many parameters and
  conditions change the index by their numbers.
-/

open Module

namespace FurtherProofs.InstantonKnot

/-- Finitely many parameters and conditions change the index by their numbers. -/
theorem isFredholm_of_fst_comp_inr {X Y Λ Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {L : Λ × X →L[ℝ] Y × Φ} {D : X →L[ℝ] Y} (hD : D.IsFredholm) (h : ∀ x, (L (0, x)).1 = D x) :
    L.IsFredholm ∧
      L.toLinearMap.index = D.toLinearMap.index + finrank ℝ Λ - finrank ℝ Φ := by
  obtain ⟨h1, h2⟩ := PropertyP.isFredholm_prod hD (.snd ℝ Y Φ ∘L L ∘L .inr ℝ Λ X)
  have h3 : D.prod (.snd ℝ Y Φ ∘L L ∘L .inr ℝ Λ X) = L ∘L .inr ℝ Λ X :=
    ContinuousLinearMap.ext fun x => Prod.ext (h x).symm rfl
  rw [h3] at h1 h2
  obtain ⟨h4, h5⟩ := PropertyP.isFredholm_of_comp_inr h1
  exact ⟨h4, by rw [h5, h2]; ring⟩

end FurtherProofs.InstantonKnot
