/-
Braided equivalence of linear braided monoidal 2-categories is reflexive.
-/
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl

/-!
# Reflexivity of braided equivalence

* `HigherFusion.areBraidedEquivalent_refl`: a linear braided monoidal 2-category is braided
  equivalent to itself by the identity homomorphism with identity cells.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- Every braiding of a linear monoidal 2-category is equivalent to itself. -/
theorem areBraidedEquivalent_refl (MB : MonoidalBicategory B)
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) :
    AreBraidedEquivalent k Br Br := by
  let S := MB.toTensorAssociator
  refine ⟨⟨MonoidalHomomorphism.ofData (SymBicatId.monoidalId MB.tensorUnit)
      (SymBicatId.monoidalId_hta1 MB) (SymBicatId.monoidalId_hta2 MB),
      fun X Y => idNat (Br.braiding.bApp X Y),
      fun {_ _ _ _} f g => SymBicatId.core_u (Br.braiding.bNat f g),
      fun X Y Z => ?_, fun X Y Z => ?_⟩, isLinearBiequivalence_refl k⟩
  · refine SymBicatId.core_id_bha1
      (t₁ := S.tensorHom (𝟙 (S.tensorObj X Y)) (𝟙 Z))
      (t₂ := S.tensorHom (𝟙 Y) (𝟙 (S.tensorObj Z X)))
      (t₃ := S.tensorHom (𝟙 X) (𝟙 (S.tensorObj Y Z)))
      (t₄ := S.tensorHom (𝟙 (S.tensorObj Y Z)) (𝟙 X))
      (t₅ := S.tensorHom (𝟙 (S.tensorObj Y X)) (𝟙 Z))
      (t₆ := S.tensorHom (𝟙 Y) (𝟙 (S.tensorObj X Z)))
      (Br.hexagonators.hexR X Y Z) _ ?_ (SymBicatId.omega X Y Z) (SymBicatId.omega_reduces X Y Z)
      (idNat _) (idNat_reduces _) (Br.braiding.bNat (𝟙 X) (𝟙 (S.tensorObj Y Z)))
      (bNat_id_reduces Br.braiding X (S.tensorObj Y Z)) (SymBicatId.omega Y Z X)
      (SymBicatId.omega_reduces Y Z X) _ ?_ _ ?_ (SymBicatId.omega Y X Z)
      (SymBicatId.omega_reduces Y X Z) _ ?_ _ ?_
    · change (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (Br.hexagonators.hexR X Y Z).inv ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = _
      simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
    · exact whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _)
    · exact tensorNat_reduces S (idNat (Br.braiding.bApp X Y)).symm (Iso.refl (𝟙 Z ≫ 𝟙 Z))
        (idNat_symm_reduces _) (refl_id_reduces Z)
    · exact whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _)
    · exact tensorNat_reduces S (Iso.refl (𝟙 Y ≫ 𝟙 Y)) (idNat (Br.braiding.bApp X Z)).symm
        (refl_id_reduces Y) (idNat_symm_reduces _)
  · refine SymBicatId.core_id_bha2
      (t₀ := S.tensorHom (𝟙 X) (𝟙 (S.tensorObj Y Z)))
      (t₁ := S.tensorHom (𝟙 X) (𝟙 (S.tensorObj Z Y)))
      (t₂ := S.tensorHom (𝟙 (S.tensorObj X Z)) (𝟙 Y))
      (t₃ := S.tensorHom (𝟙 (S.tensorObj Z X)) (𝟙 Y))
      (t₄ := S.tensorHom (𝟙 (S.tensorObj X Y)) (𝟙 Z))
      (t₅ := S.tensorHom (𝟙 Z) (𝟙 (S.tensorObj X Y)))
      (Br.hexagonators.hexS X Y Z) _ ?_
      _ (SymBicatId.omegaStar_reduces (U := MB.tensorUnit) X Y Z) _ (idNat_reduces _)
      _ (bNat_id_reduces Br.braiding (S.tensorObj X Y) Z)
      _ (SymBicatId.omegaStar_reduces (U := MB.tensorUnit) Z X Y)
      _ (whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _))
      _ (tensorNat_reduces S (q₁ := 𝟙 X) (q₂ := 𝟙 (S.tensorObj Y Z)) _ _ (refl_id_reduces X)
        (idNat_symm_reduces _))
      _ (SymBicatId.omegaStar_reduces (U := MB.tensorUnit) X Z Y)
      _ (whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _))
      _ (tensorNat_reduces S (q₁ := 𝟙 (S.tensorObj X Z)) (q₂ := 𝟙 Y) _ _ (idNat_symm_reduces _)
        (refl_id_reduces Y))
    show (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (Br.hexagonators.hexS X Y Z).inv ≫ (𝟙 _ ≫ _ ◁ 𝟙 _) = _
    simp

end HigherFusion
