import Canon.Lemmas.FurtherTheory.UnitaryDimension.Minimal
import Canon.Lemmas.TensorCat.Unitary.Dimension

/-!
# Normalised solutions of least squared norm are standard

* `FurtherTheory.UnitaryDim.exists_standard_of_normalized`: a normalised solution whose squared
  norm is the dimension is a sum of normalised solutions of orthogonal simple summands.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherTheory.UnitaryDim

open TensorCat DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- **Equality holds only for standard solutions**: a normalised solution whose squared norm is
the dimension is a sum of normalised solutions of orthogonal simple summands. -/
theorem exists_standard_of_normalized {X Y : C} (P : ExactPairing X Y)
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (FPdim X : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (FPdim X : ℂ) • 𝟙 (𝟙_ C)) :
    ∃ (n : ℕ) (S T : Fin n → C) (w : ∀ i, S i ⟶ X) (v : ∀ i, T i ⟶ Y)
      (Q : ∀ i, ExactPairing (S i) (T i)),
      (∀ i, Simple (S i) ∧ Simple (T i)) ∧
      (∀ i, w i ≫ dagger (w i) = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → w i ≫ dagger (w j) = 0) ∧
      ∑ i, dagger (w i) ≫ w i = 𝟙 X ∧
      (∀ i, v i ≫ dagger (v i) = 𝟙 (T i)) ∧ (∀ i j, i ≠ j → v i ≫ dagger (v j) = 0) ∧
      ∑ i, dagger (v i) ≫ v i = 𝟙 Y ∧
      (∀ i, (Q i).coevaluation' ≫ dagger (Q i).coevaluation' =
        dagger (Q i).evaluation' ≫ (Q i).evaluation') ∧
      dagger P.evaluation' = ∑ i, dagger (Q i).evaluation' ≫ (v i ⊗ₘ w i) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain ⟨-, Y₀, P₀, n, S, T, w, v, Q, e1, e2, hs, hw, hw0, hws, hv, hv0, hvs, hQ, hP⟩ :=
    (isUnitaryDim_iff (X := X) (d := FPdim X)).2 rfl
  replace hs : ∀ i, Simple (S i) ∧ Simple (T i) := fun i =>
    (hs i).imp (isSimpleObject_iff_simple_of_isSemisimple ℂ (S i)).1
      (isSimpleObject_iff_simple_of_isSemisimple ℂ (T i)).1
  obtain ⟨hR, -⟩ := traces_eq_of_normalized P h1 h2
  obtain ⟨hR₀, -⟩ := traces_eq_of_normalized P₀ e1 e2
  obtain ⟨ψ, hψ⟩ := exists_coevaluation_comp_whiskerLeft_eq P₀ P.coevaluation'
  obtain ⟨hu, hu'⟩ := comp_dagger_eq_id_of_rightTr_eq_fpTrace P₀ P hR₀ hR hψ
  have hev : ψ ▷ X ≫ P.evaluation' = P₀.evaluation' := by
    have h := whiskerRight_comp_evaluation_of_mate P P₀ (f := 𝟙 X) (k := ψ)
      (by rw [id_whiskerRight, Category.comp_id, hψ])
    rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  have hPe : P.evaluation' = dagger ψ ▷ X ≫ P₀.evaluation' := by
    rw [← hev, ← comp_whiskerRight_assoc, hu', id_whiskerRight, Category.id_comp]
  refine ⟨n, S, T, w, fun i => v i ≫ ψ, Q, hs, hw, hw0, hws, fun i => ?_, fun i j h => ?_, ?_,
    hQ, ?_⟩
  · rw [dagger_comp, Category.assoc, ← Category.assoc ψ, hu, Category.id_comp, hv]
  · rw [dagger_comp, Category.assoc, ← Category.assoc ψ, hu, Category.id_comp, hv0 i j h]
  · calc ∑ i, dagger (v i ≫ ψ) ≫ v i ≫ ψ
        = dagger ψ ≫ (∑ i, dagger (v i) ≫ v i) ≫ ψ := by
          simp only [dagger_comp, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      _ = 𝟙 Y := by rw [hvs, Category.id_comp, hu']
  · rw [hPe, dagger_comp, dagger_whiskerRight, dagger_dagger, hP, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]

end FurtherTheory.UnitaryDim
