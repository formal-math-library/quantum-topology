/-
The monoidality cells of a half-braiding, read at an object, are natural in the object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FamilyNaturality

/-!
# Naturality of the monoidality cells at an object

The components of a 2-morphism of linear module endofunctors form a modification. So the
isomorphism `splitIso` of `h_{X ⊗ Y}` with `h_X` followed by the image of `h_Y` is compatible with
the naturality squares of the three transformations.

* `FurtherProofs.EmergentFermions.squareComm_cellApp`: the components of a 2-morphism.
* `FurtherProofs.EmergentFermions.squareComm_splitIso`: the monoidality cell.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' Y P : LinearModuleEnd k A}

/-- The components of a 2-morphism are natural. -/
theorem squareComm_cellApp {f g : X ⟶ X'} (η : f ⟶ g) {m m' : M} (φ : m ⟶ m') :
    SquareComm (f.hom.trans.naturality φ) (g.hom.trans.naturality φ) (cellApp k A η m)
      (cellApp k A η m') :=
  η.hom.1.as.naturality φ

variable {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}

/-- **The isomorphisms `splitIso` are natural in the object.** -/
theorem squareComm_splitIso
    (R : MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y) {m m' : M} (φ : m ⟶ m') :
    SquareComm ((h ((OppEnd.monoidal k A).tensorObj X Y)).hom.trans.naturality φ)
      (CategoryTheory.Bicategory.pasteNat ((h X).hom.trans.naturality (Y.1.map φ))
        (X.1.toPseudofunctor.mapSquare ((h Y).hom.trans.naturality φ)))
      (splitIso k A R m).hom (splitIso k A R m').hom := by
  let N := (h ((OppEnd.monoidal k A).tensorObj X Y)).hom.trans.naturality φ
  let I := idNat (X.1.map (P.1.map (Y.1.map φ)))
  let L := ((tensorAssociator k A).tensorHom (𝟙 X) (h Y)).hom.trans.naturality φ
  have h₀ := SquareComm.inv (ρ_ _) (ρ_ _) (SquareComm.rightUnitor_hom N)
  have h₁ := SquareComm.leftUnitor_inv (CategoryTheory.Bicategory.pasteNat N (idNat _))
  have h₂ := ((squareComm_readRight k A (h X) Y φ).whiskerRight
    (CategoryTheory.Bicategory.pasteNat I L)).comp
      (SquareComm.whiskerLeft ((h X).hom.trans.naturality (Y.1.map φ))
        (((SquareComm.refl I).whiskerRight L).comp
          ((squareComm_readLeft k A X (h Y) φ).whiskerLeft I)))
  have h₃ := (SquareComm.leftUnitor_hom
    (X.1.toPseudofunctor.mapSquare ((h Y).hom.trans.naturality φ))).whiskerLeft
      ((h X).hom.trans.naturality (Y.1.map φ))
  exact h₀.comp (h₁.comp ((squareComm_cellApp k A R.hom φ).comp (h₂.comp h₃)))

end FurtherProofs.EmergentFermions

end
