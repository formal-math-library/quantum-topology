/-
Fredholm operators with finitely many parameters and conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionOperator

/-!
# Finitely many parameters

A Fredholm operator with finitely many parameters stays one if the parameters are fixed, and
finitely many parameters and conditions change the index by their numbers.

## Main results

* `FurtherProofs.InstantonKnot.isFredholm_comp_inr`: fixed parameters.
* `FurtherProofs.InstantonKnot.isFredholm_of_fst_comp_inr`: the index.
-/

open Module

namespace FurtherProofs.InstantonKnot

/-- **Fredholm operators for fixed parameters**, if there are finitely many of them. -/
theorem isFredholm_comp_inr {Λ X Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {L : Λ × X →L[ℝ] Y} (h : L.IsFredholm) : (L ∘L .inr ℝ Λ X).IsFredholm := by
  set f : X →ₗ[ℝ] Λ × X := LinearMap.inr ℝ Λ X
  obtain ⟨v, hv⟩ := h.exists_isQuasiInverse
  have h1 : (LinearMap.snd ℝ Λ X).IsQuasiInverse f := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · have h0 : LinearMap.snd ℝ Λ X ∘ₗ f - .id = 0 := sub_eq_zero.2 rfl
      rw [h0]
      exact .zero
    · have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inl ℝ Λ X)).comp_right
        (LinearMap.fst ℝ Λ X)
      exact (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x =>
        Prod.ext (by simp [f]) (by simp [f]))).mpr h0
  exact .of_isQuasiInverse (v := .snd ℝ Λ X ∘L v) (h1.comp hv)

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
