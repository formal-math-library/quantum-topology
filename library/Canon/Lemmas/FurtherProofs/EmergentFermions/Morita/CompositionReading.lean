/-
Composition of module endofunctors, read at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeSplit

/-!
# Associators of composition at an object

At an object the associators of the composition of linear module endofunctors are identities, and
their naturality squares at a 1-morphism and two identities read as identity squares. They are the
inverses of those for the composition in the other order.

* `FurtherProofs.EmergentFermions.reads_endAssocNat_left`,
  `FurtherProofs.EmergentFermions.reads_endAssocNat_middle`,
  `FurtherProofs.EmergentFermions.reads_endAssocNat_right`: the squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.LinearModuleEnd (cellApp)

/-- A rebracketing and its inverse read alike. -/
theorem core_readsInverseSquare {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p q : Q} {L R u : p ⟶ q}
    (φ : L ≅ R) (eL : L ≅ u) (eR : R ≅ u)
    (h : Reads ((ρ_ L).hom ≫ φ.hom ≫ (λ_ R).inv) (readComp eL (Iso.refl (𝟙 q)))
      (readComp (Iso.refl (𝟙 p)) eR) ((ρ_ u).hom ≫ (λ_ u).inv)) :
    Reads ((ρ_ R).hom ≫ φ.inv ≫ (λ_ L).inv) (readComp eR (Iso.refl (𝟙 q)))
      (readComp (Iso.refl (𝟙 p)) eL) ((ρ_ u).hom ≫ (λ_ u).inv) := by
  have e : φ.hom ≫ eR.hom = eL.hom := by
    refine (cancel_mono (λ_ u).inv).1 ?_
    simpa [Reads, readComp] using h
  simp [Reads, readComp, ← e]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' Y Y' Z Z' : LinearModuleEnd k A}

/-- The naturality of the associators of composition at the first factor. -/
theorem reads_endAssocNat_left (f : X ⟶ X') (Y Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A
        ((LinearModuleEnd.monoidal k A).toTensorAssociator.assocNat f (𝟙 Y) (𝟙 Z)).hom m)
      (readComp (OppEnd.readLeft k A Z ((OppEnd.tensorAssociator k A).tensorHom (𝟙 Y) f) m ≪≫
        Z.1.toPseudofunctor.map₂Iso (OppEnd.readLeft k A Y f m)) (Iso.refl _))
      (readComp (Iso.refl _) (OppEnd.readLeftPair k A Z Y f m)) ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [cellApp_endAssocNat]
  exact core_readsInverseSquare (Q := M) _ _ _ ((OppEnd.reads_assocNat_left k A Z Y f m).of_eq
    (OppEnd.cellApp_assocNat_eq k A (𝟙 Z) (𝟙 Y) f m).symm rfl)

/-- The naturality of the associators of composition at the second factor. -/
theorem reads_endAssocNat_middle (X : LinearModuleEnd k A) (g : Y ⟶ Y') (Z : LinearModuleEnd k A)
    (m : M) :
    Reads (cellApp k A
        ((LinearModuleEnd.monoidal k A).toTensorAssociator.assocNat (𝟙 X) g (𝟙 Z)).hom m)
      (readComp (OppEnd.readLeft k A Z ((OppEnd.tensorAssociator k A).tensorHom g (𝟙 X)) m ≪≫
        Z.1.toPseudofunctor.map₂Iso (OppEnd.readRight k A g X m)) (Iso.refl _))
      (readComp (Iso.refl _)
        (OppEnd.readRight k A ((OppEnd.tensorAssociator k A).tensorHom (𝟙 Z) g) X m ≪≫
          OppEnd.readLeft k A Z g (X.1.obj m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [cellApp_endAssocNat]
  exact core_readsInverseSquare (Q := M) _ _ _ ((OppEnd.reads_assocNat_middle k A Z g X m).of_eq
    (OppEnd.cellApp_assocNat_eq k A (𝟙 Z) g (𝟙 X) m).symm rfl)

/-- The naturality of the associators of composition at the third factor. -/
theorem reads_endAssocNat_right (X Y : LinearModuleEnd k A) (h : Z ⟶ Z') (m : M) :
    Reads (cellApp k A
        ((LinearModuleEnd.monoidal k A).toTensorAssociator.assocNat (𝟙 X) (𝟙 Y) h).hom m)
      (readComp (OppEnd.readRightPair k A h Y X m) (Iso.refl _))
      (readComp (Iso.refl _)
        (OppEnd.readRight k A ((OppEnd.tensorAssociator k A).tensorHom h (𝟙 Y)) X m ≪≫
          OppEnd.readRight k A h Y (X.1.obj m)))
      ((ρ_ _).hom ≫ (λ_ _).inv) := by
  rw [cellApp_endAssocNat]
  exact core_readsInverseSquare (Q := M) _ _ _ ((OppEnd.reads_assocNat_right k A h Y X m).of_eq
    (OppEnd.cellApp_assocNat_eq k A h (𝟙 Y) (𝟙 X) m).symm rfl)

end FurtherProofs.EmergentFermions

end
