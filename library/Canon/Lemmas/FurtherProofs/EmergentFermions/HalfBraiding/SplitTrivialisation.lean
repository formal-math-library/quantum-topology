/-
Trivialisations at tensor products in steps.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NaturalPassages

/-!
# Trivialisations at tensor products in steps

The double passage of `x` past `y ⊗ z` is decomposed by two hexagon cells into those past `z` and
past `y`. So the trivialisation at `y ⊗ z` that is pasted from trivialisations at `y` and `z` takes
four steps, each of which is natural.

* `FurtherProofs.EmergentFermions.splitCell`, `FurtherProofs.EmergentFermions.joinCell`
* `FurtherProofs.EmergentFermions.factorsCell_eq`
* `FurtherProofs.EmergentFermions.squareComm_splitCell`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

section Cells

variable {x y z : M}
  {bxy : S.tensorObj x y ⟶ S.tensorObj y x} {byx : S.tensorObj y x ⟶ S.tensorObj x y}
  {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
  {bP : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {bP' : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  (R : S.assocApp x y z ≫ bP ≫ S.assocApp y z x ≅
      S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz)
  (Q : S.assocInvApp y z x ≫ bP' ≫ S.assocInvApp x y z ≅
      S.tensorHom (𝟙 y) bzx ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z))

/-- A double passage of `x` past `y ⊗ z`, decomposed by two hexagon cells. -/
def splitCell : S.assocApp x y z ≫ (bP ≫ bP') ≫ S.assocInvApp x y z ≅
    (S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z) ≫
      (S.tensorHom (𝟙 y) bxz ≫ S.tensorHom (𝟙 y) bzx) ≫
        S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (S.assocApp x y z ≫ bP)
      (whiskerRightIso (S.assocUnitIso y z x) (bP' ≫ S.assocInvApp x y z)) ≪⊗≫
    whiskerRightIso R (S.assocInvApp y z x ≫ bP' ≫ S.assocInvApp x y z) ≪⊗≫
    whiskerLeftIso (S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz) Q ≪⊗≫
    Iso.refl _

/-- The middle of the decomposition, once it is trivialised. -/
def joinCell : (S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z) ≫
      𝟙 (S.tensorObj y (S.tensorObj x z)) ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z) ≅
    S.tensorHom bxy (𝟙 z) ≫ S.tensorHom byx (𝟙 z) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (S.tensorHom bxy (𝟙 z))
    (whiskerRightIso (S.assocUnitIso y x z).symm (S.tensorHom byx (𝟙 z))) ≪⊗≫ Iso.refl _

variable {R Q}

/-- Trivialisations at two factors give one at the tensor product in steps. -/
theorem factorsCell_eq (ty : bxy ≫ byx ≅ 𝟙 _) (tz : bxz ≫ bzx ≅ 𝟙 _) :
    Descent.factorsCell R Q ty tz = (splitCell R Q).hom ≫
      (S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z) ◁
        (((leftComp y bxz bzx).inv ≫ leftMap₂ y tz.hom ≫
          (S.tensorIdIso y (S.tensorObj x z)).hom) ▷
            (S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z))) ≫ joinCell.hom ≫
        (rightComp bxy byx z).inv ≫ rightMap₂ ty.hom z ≫
          (S.tensorIdIso (S.tensorObj x y) z).hom := by
  simp [Descent.factorsCell, splitCell, joinCell, bicategoricalComp, bicategoricalIsoComp]

end Cells

section Squares

variable {x x' y y' z z' : M} {g : x ⟶ x'} {p : y ⟶ y'} {q : z ⟶ z'}
  {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  {P' : S.tensorObj x' (S.tensorObj y' z') ⟶ S.tensorObj (S.tensorObj y' z') x'}
  {Q' : S.tensorObj (S.tensorObj y' z') x' ⟶ S.tensorObj x' (S.tensorObj y' z')}
  {bxy : S.tensorObj x y ⟶ S.tensorObj y x} {byx : S.tensorObj y x ⟶ S.tensorObj x y}
  {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
  {bxy' : S.tensorObj x' y' ⟶ S.tensorObj y' x'} {byx' : S.tensorObj y' x' ⟶ S.tensorObj x' y'}
  {bxz' : S.tensorObj x' z' ⟶ S.tensorObj z' x'} {bzx' : S.tensorObj z' x' ⟶ S.tensorObj x' z'}
  {nP : S.tensorHom g (S.tensorHom p q) ≫ P' ≅ P ≫ S.tensorHom (S.tensorHom p q) g}
  {nQ : S.tensorHom (S.tensorHom p q) g ≫ Q' ≅ Q ≫ S.tensorHom g (S.tensorHom p q)}
  {nxy : S.tensorHom g p ≫ bxy' ≅ bxy ≫ S.tensorHom p g}
  {nyx : S.tensorHom p g ≫ byx' ≅ byx ≫ S.tensorHom g p}
  {nxz : S.tensorHom g q ≫ bxz' ≅ bxz ≫ S.tensorHom q g}
  {nzx : S.tensorHom q g ≫ bzx' ≅ bzx ≫ S.tensorHom g q}
  {R : S.assocApp x y z ≫ P ≫ S.assocApp y z x ≅
    S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz}
  {R' : S.assocApp x' y' z' ≫ P' ≫ S.assocApp y' z' x' ≅
    S.tensorHom bxy' (𝟙 z') ≫ S.assocApp y' x' z' ≫ S.tensorHom (𝟙 y') bxz'}
  {V : S.assocInvApp y z x ≫ Q ≫ S.assocInvApp x y z ≅
    S.tensorHom (𝟙 y) bzx ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z)}
  {V' : S.assocInvApp y' z' x' ≫ Q' ≫ S.assocInvApp x' y' z' ≅
    S.tensorHom (𝟙 y') bzx' ≫ S.assocInvApp y' x' z' ≫ S.tensorHom byx' (𝟙 z')}

/-- The decomposition of a double passage is natural. -/
theorem squareComm_splitCell
    (hR : SquareComm (pasteNat (S.assocNat g p q) (pasteNat nP (S.assocNat p q g)))
      (pasteNat (S.tensorNat nxy (idNat q))
        (pasteNat (S.assocNat p g q) (S.tensorNat (idNat p) nxz))) R.hom R'.hom)
    (hV : SquareComm (pasteNat (S.assocInvNat p q g) (pasteNat nQ (S.assocInvNat g p q)))
      (pasteNat (S.tensorNat (idNat p) nzx)
        (pasteNat (S.assocInvNat p g q) (S.tensorNat nyx (idNat q)))) V.hom V'.hom) :
    SquareComm (pasteNat (S.assocNat g p q) (pasteNat (pasteNat nP nQ) (S.assocInvNat g p q)))
      (pasteNat (pasteNat (S.tensorNat nxy (idNat q)) (S.assocNat p g q))
        (pasteNat (pasteNat (S.tensorNat (idNat p) nxz) (S.tensorNat (idNat p) nzx))
          (pasteNat (S.assocInvNat p g q) (S.tensorNat nyx (idNat q)))))
      (splitCell R V).hom (splitCell R' V').hom := by
  simp only [splitCell, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible exact hR
    | with_reducible exact hV
    | with_reducible exact S.assocUnitIso_squareComm _ _ _
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight

/-- The trivialised middle is natural. -/
theorem squareComm_joinCell : SquareComm
    (pasteNat (pasteNat (S.tensorNat nxy (idNat q)) (S.assocNat p g q))
      (pasteNat (idNat (S.tensorHom p (S.tensorHom g q)))
        (pasteNat (S.assocInvNat p g q) (S.tensorNat nyx (idNat q)))))
    (pasteNat (S.tensorNat nxy (idNat q)) (S.tensorNat nyx (idNat q)))
    (joinCell (bxy := bxy) (byx := byx)).hom (joinCell (bxy := bxy') (byx := byx')).hom := by
  simp only [joinCell, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible exact S.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight

end Squares

end FurtherProofs.EmergentFermions

end
