import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Passes
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.InvertibleAut

/-!
# Twists of morphisms that pass an object

A morphism that passes an invertible object as the braiding does differs from it by an endomorphism
of what passes.

## Main definitions

* `FurtherProofs.EmergentFermions.Twists`: the morphism is the braiding up to an endomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {X Y Z A : M}

/-- What is passed determines what passes. -/
theorem Passes.smul_eq_smul [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
    {s s' : ℂ} {u u' : X ⟶ Z} {v : Y ⟶ Z} {n : X ⊗ A ⟶ A ⊗ Y} (h : Passes s u v n)
    (h' : Passes s' u' v n) (hA : ¬ Limits.IsZero A) : s • u = s' • u' := by
  refine TensorCat.IsFusion.eq_of_whiskerRight_eq ℂ hA ((cancel_mono (β_ Z A).hom).1 ?_)
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.smul_comp]
  exact h.symm.trans h'

/-- The morphism passes `A` as the braiding of `X` does, up to the endomorphism `U`. -/
def Twists (n : (X ⊗ 𝟙_ M) ⊗ A ⟶ A ⊗ (𝟙_ M ⊗ X)) (U : X ⟶ X) : Prop :=
  Passes 1 ((ρ_ X).hom ≫ U) (λ_ X).hom n

variable {n : (X ⊗ 𝟙_ M) ⊗ A ⟶ A ⊗ (𝟙_ M ⊗ X)} {U : X ⟶ X}

theorem twists_iff : Twists n U ↔ n = ((ρ_ X).hom ≫ U) ▷ A ≫ (β_ X A).hom ≫ A ◁ (λ_ X).inv := by
  refine ⟨fun h => ?_, fun h => Eq.trans ?_ (one_smul ℂ _).symm⟩
  · have h' := Eq.trans h (one_smul ℂ _)
    rw [← Category.assoc, ← h', Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
  · rw [h, Category.assoc, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.comp_id]

/-- What passes an invertible object has a twist. -/
theorem exists_twists (hA : TensorCat.IsInvertible A) (n : (X ⊗ 𝟙_ M) ⊗ A ⟶ A ⊗ (𝟙_ M ⊗ X)) :
    ∃ U, Twists n U := by
  obtain ⟨U, hU⟩ := (TensorCat.whiskerRight_bijective_of_isInvertible hA X X).2
    ((ρ_ X).inv ▷ A ≫ n ≫ A ◁ (λ_ X).hom ≫ (β_ X A).inv)
  replace hU : U ▷ A = _ := hU
  refine ⟨U, Eq.trans ?_ (one_smul ℂ _).symm⟩
  rw [comp_whiskerRight, hU]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight_assoc]

/-- Morphisms of what passes commute with the twists. -/
theorem Twists.comm_iff {m : (Y ⊗ 𝟙_ M) ⊗ A ⟶ A ⊗ (𝟙_ M ⊗ Y)} {V : Y ⟶ Y} (hU : Twists n U)
    (hV : Twists m V) (hA : TensorCat.IsInvertible A) (η : X ⟶ Y) :
    (η ⊗ₘ 𝟙 (𝟙_ M)) ▷ A ≫ m = n ≫ A ◁ (𝟙 (𝟙_ M) ⊗ₘ η) ↔ U ≫ η = η ≫ V := by
  rw [twists_iff.1 hU, twists_iff.1 hV,
    ← (TensorCat.whiskerRight_bijective_of_isInvertible hA X Y).1.eq_iff, eq_comm]
  have h₁ : (((ρ_ X).hom ≫ U) ▷ A ≫ (β_ X A).hom ≫ A ◁ (λ_ X).inv) ≫ A ◁ (𝟙 (𝟙_ M) ⊗ₘ η) =
      (ρ_ X).hom ▷ A ≫ (U ≫ η) ▷ A ≫ (β_ Y A).hom ≫ A ◁ (λ_ Y).inv := by
    rw [id_tensorHom, Category.assoc, Category.assoc, ← whiskerLeft_comp,
      ← leftUnitor_inv_naturality, whiskerLeft_comp,
      ← BraidedCategory.braiding_naturality_left_assoc]
    simp only [comp_whiskerRight, Category.assoc]
  have h₂ : (η ⊗ₘ 𝟙 (𝟙_ M)) ▷ A ≫ ((ρ_ Y).hom ≫ V) ▷ A ≫ (β_ Y A).hom ≫ A ◁ (λ_ Y).inv =
      (ρ_ X).hom ▷ A ≫ (η ≫ V) ▷ A ≫ (β_ Y A).hom ≫ A ◁ (λ_ Y).inv := by
    rw [← comp_whiskerRight_assoc, tensorHom_id, rightUnitor_naturality_assoc]
    simp only [comp_whiskerRight, Category.assoc]
  rw [h₁, h₂, cancel_epi, cancel_mono]

/-- The twist of an isomorphism is one. -/
theorem Twists.isIso (h : Twists n U) (_ : IsIso n) (hA : TensorCat.IsInvertible A) : IsIso U := by
  have e : U ▷ A = (ρ_ X).inv ▷ A ≫ n ≫ A ◁ (λ_ X).hom ≫ (β_ X A).inv := by
    rw [twists_iff.1 h]
    simp only [comp_whiskerRight, Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id,
      Category.comp_id, inv_hom_whiskerRight_assoc]
  have : IsIso (U ▷ A) := e ▸ inferInstance
  have hb := TensorCat.whiskerRight_bijective_of_isInvertible hA X X
  obtain ⟨V, hV⟩ := hb.2 (inv (U ▷ A))
  replace hV : V ▷ A = _ := hV
  exact ⟨V, hb.1 (by simp [hV]), hb.1 (by simp [hV])⟩

/-- The twist is unique. -/
theorem Twists.unique {V : X ⟶ X} (hU : Twists n U) (hV : Twists n V)
    (hA : TensorCat.IsInvertible A) : U = V := by
  have h := (hU.comm_iff hV hA (𝟙 X)).1 (by simp)
  simpa using h

end FurtherProofs.EmergentFermions
