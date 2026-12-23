/-
Pentagon cells over a pentagonator along a homomorphism.
-/
import Canon.Lemmas.Bicategory.LiftComparison

/-!
# The pentagon cells over a pentagonator

Let `H` be homomorphism data that are an equivalence on every category of 1-cells.  In the squares
of (HTA1) there is exactly one family of cells `pentagonCell` over a pentagonator of the target.
It lies over the pentagonator at four arbitrary 1-cells (`overCell_pentagonCell`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

open CategoryTheory.Bicategory.MonoidalHomomorphismData

/-- A cell over a cell between a composite of three and one of two gives commuting pastings of
squares. -/
theorem legsComm_sqVPaste₃_of_overCell {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] {F : B ⥤ᵖ D} {z w x y w' : D} {X Y Z W Y' : B}
    {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z} {e₃ : y ⟶ F.obj W}
    {d : w' ⟶ F.obj Y'} {u : z ⟶ w} {v : w ⟶ x} {r : x ⟶ y} {u' : z ⟶ w'} {v' : w' ⟶ y}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {f' : X ⟶ Y'} {g' : Y' ⟶ W}
    {n : u ≫ e' ≅ e ≫ F.map f} {m : v ≫ e'' ≅ e' ≫ F.map g} {l : r ≫ e₃ ≅ e'' ≫ F.map h}
    {n' : u' ≫ d ≅ e ≫ F.map f'} {m' : v' ≫ e₃ ≅ d ≫ F.map g'} {t : u ≫ v ≫ r ≅ u' ≫ v'}
    {s : f ≫ g ≫ h ≅ f' ≫ g'}
    (hs : F.OverCell (F.compOver n (F.compOver m l)) (F.compOver n' m') t.hom s.hom) :
    LegsComm (Bicategory.sqVPaste n (Bicategory.sqVPaste m l)) (Bicategory.sqVPaste n' m') t.hom
      ((F.mapComp₃ f g h).symm ≪≫ F.map₂Iso s ≪≫ F.mapComp f' g').hom := by
  have h₁ := (Pseudofunctor.OverCell.compOver₃_legsComm n m l).comp (LegsComm.comp hs
    (LegsComm.inv (Iso.refl _) (F.mapComp f' g').symm
      (Pseudofunctor.OverCell.compOver_legsComm n' m')))
  refine LegsComm.of_eq h₁ ?_ ?_ <;> simp

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U') [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (π : Pentagonator S')

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The end of the squares of (HTA1) is an equivalence. -/
theorem isEquivalence_pentagonEnd (A B C D : M) :
    Bicategory.IsEquivalence (H.tensorEnd (H.χLeft A B C) (𝟙 (H.obj D))) :=
  isEquivalence_tensorEnd (isEquivalence_tensorEnd (isEquivalence_χApp A B) (.id _)) (.id _)

/-- The pentagon cell over that of a pentagonator, in the squares of (HTA1). -/
def pentagonCell (A B C D : M) :
    S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.assocApp A (S.tensorObj B C) D ≫
        S.tensorHom (𝟙 A) (S.assocApp B C D) ≅
      S.assocApp (S.tensorObj A B) C D ≫ S.assocApp A B (S.tensorObj C D) :=
  H.toPseudofunctor.reflect₂Iso (isEquivalence_pentagonEnd H A B C D)
    (H.toPseudofunctor.compOver (H.pentagonFirst A B C D)
      (H.toPseudofunctor.compOver (H.pentagonMiddle A B C D) (H.pentagonLast A B C D)))
    (H.toPseudofunctor.compOver (H.pentagonSecond A B C D) (H.pentagonFourth A B C D))
    (π.app (H.obj A) (H.obj B) (H.obj C) (H.obj D))

/-- The pentagon cells satisfy (HTA1). -/
theorem legsComm_pentagonCell (A B C D : M) :
    LegsComm
      (sqVPaste (H.pentagonFirst A B C D)
        (sqVPaste (H.pentagonMiddle A B C D) (H.pentagonLast A B C D)))
      (sqVPaste (H.pentagonSecond A B C D) (H.pentagonFourth A B C D))
      (π.app (H.obj A) (H.obj B) (H.obj C) (H.obj D)).hom
      ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (pentagonCell H π A B C D) ≪≫ H.mapComp _ _).hom :=
  legsComm_sqVPaste₃_of_overCell
    (H.toPseudofunctor.overCell_reflect₂ (isEquivalence_pentagonEnd H A B C D) _ _ _)

variable {H π} {P Q R T : M'} {A B C E : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B)
  (e₃ : R ⟶ H.obj C) (e₄ : T ⟶ H.obj E)

/-- The square under the source of a pentagon cell. -/
abbrev pentagonSourceOver :=
  H.toPseudofunctor.compOver
    (H.tensorSquare (H.ωSquareAt e₁ e₂ e₃) (H.toPseudofunctor.idOver e₄))
    (H.toPseudofunctor.compOver (H.ωSquareAt e₁ (H.tensorEnd e₂ e₃) e₄)
      (H.tensorSquare (H.toPseudofunctor.idOver e₁) (H.ωSquareAt e₂ e₃ e₄)))

/-- The square under the target of a pentagon cell. -/
abbrev pentagonTargetOver :=
  H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd e₁ e₂) e₃ e₄)
    (H.ωSquareAt e₁ e₂ (H.tensorEnd e₃ e₄))

/-- The pentagon cells lie over the pentagonator at four arbitrary 1-cells. -/
theorem overCell_pentagonCell :
    H.toPseudofunctor.OverCell (pentagonSourceOver e₁ e₂ e₃ e₄) (pentagonTargetOver e₁ e₂ e₃ e₄)
      (π.app P Q R T).hom (pentagonCell H π A B C E).hom := by
  let θ' := SymBicatGeneral.idMTD H
  have hω : θ'.AssocCube := θ'.mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 H)
  let f₁ := rhoFace (ρ_ e₁)
  let f₂ := rhoFace (ρ_ e₂)
  let f₃ := rhoFace (ρ_ e₃)
  let f₄ := rhoFace (ρ_ e₄)
  let f₁₂ := rhoFace (Iso.refl (S'.tensorHom e₁ e₂ ≫ H.χApp A B))
  let f₂₃ := rhoFace (Iso.refl (S'.tensorHom e₂ e₃ ≫ H.χApp B C))
  let f₃₄ := rhoFace (Iso.refl (S'.tensorHom e₃ e₄ ≫ H.χApp C E))
  have h₁ := θ'.tensorSquareCube (ωSquareAt_cube e₁ e₂ e₃) (idOver_cube (H := H) e₄)
  have h₂ := θ'.ωAtCube hω f₁ f₂₃ f₄
  have h₃ := θ'.tensorSquareCube (idOver_cube (H := H) e₁) (ωSquareAt_cube e₂ e₃ e₄)
  have h₄ := (θ'.ωAtCube hω f₁₂ f₃ f₄).congr_cube
    (eL := Iso.refl _) (eL' := Iso.refl _)
    (eR := H.tensorEndIso (Iso.refl _) (Iso.refl _))
    (eR' := H.tensorEndIso (Iso.refl _) (H.unitEnd C E))
    (R' := θ'.endFace f₁₂ f₃₄)
    (W := H.ωSquareAt (H.tensorEnd e₁ e₂) e₃ e₄) (W' := H.pentagonSecond A B C E)
    (SquareComm.whiskerRight (S'.tensorNat_squareComm (SquareComm.refl _)
      (endFace_unitEnd_squareComm e₃ e₄)) _)
    (SquareComm.refl _) (by simp [SquareComm, TensorAssociator.tensorHomIso_refl])
        (conjSquare_squareComm _ _ _)
  have h₅ := (θ'.ωAtCube hω f₁ f₂ f₃₄).congr_cube
    (eR := Iso.refl _) (eR' := Iso.refl _)
    (eL := H.tensorEndIso (Iso.refl _) (Iso.refl _))
    (eL' := H.tensorEndIso (H.unitEnd A B) (Iso.refl _))
    (L' := θ'.endFace f₁₂ f₃₄)
    (W := H.ωSquareAt e₁ e₂ (H.tensorEnd e₃ e₄)) (W' := H.pentagonFourth A B C E)
    (SquareComm.refl _)
    (SquareComm.whiskerRight (S'.tensorNat_squareComm (endFace_unitEnd_squareComm e₁ e₂)
      (SquareComm.refl _)) _)
    (by simp [SquareComm, TensorAssociator.tensorHomIso_refl]) (conjSquare_squareComm _ _ _)
  have h := LegsComm.of_cubes (λ_ (𝟙 _)) (SquareComm.stack h₁ (SquareComm.stack h₂ h₃))
    (SquareComm.stack h₄ h₅) (π.app_squareComm e₁ e₂ e₃ e₄)
    (((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ'.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ'.naturality_symm_mapComp _ _))).comp <|
      (θ'.naturality_symm_map₂ _).comp (θ'.naturality_symm_mapComp _ _))
    (legsComm_pentagonCell H π A B C E)
  have h' := ((LegsComm.inv (Iso.refl _) (H.mapComp₃ _ _ _).symm
    (Pseudofunctor.OverCell.compOver₃_legsComm _ _ _)).comp h).comp
    (Pseudofunctor.OverCell.compOver_legsComm _ _)
  refine LegsComm.of_eq h' ?_ ?_ <;> simp [Pseudofunctor.mapComp₃]

end FurtherProofs.EmergentFermions

end
