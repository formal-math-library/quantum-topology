/-
Trivialised double half-braidings of a tensor product.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NaturalPassages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossHexagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract

/-!
# Trivialisations for a tensor product

The objects `x` and `y` pass `z` and `z` passes them back. Trivialisations of these double passages
give one of the double passage of `x ⊗ y` past `z`.

## Main definitions

* `FurtherProofs.EmergentFermions.firstTensorCell`,
  `FurtherProofs.EmergentFermions.firstFactorsCell`: the trivialisation at once and factor by
  factor.
* `FurtherProofs.EmergentFermions.IsTensorTrivialisation`

## Main results

* `FurtherProofs.EmergentFermions.exists_isTensorTrivialisation`
* `FurtherProofs.EmergentFermions.IsTensorTrivialisation.squareComm`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

section Cells

variable (S : TensorAssociator M) (x y z : M)

/-- A trivialised double passage of `x ⊗ y` past `z`, between the associators. -/
def firstTensorCell {P : S.tensorObj (S.tensorObj x y) z ⟶ S.tensorObj z (S.tensorObj x y)}
    {Q : S.tensorObj z (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) z} (T : P ≫ Q ≅ 𝟙 _) :
    S.assocInvApp x y z ≫ (P ≫ Q) ≫ S.assocApp x y z ⟶ 𝟙 (S.tensorObj x (S.tensorObj y z)) :=
  𝟙 _ ⊗≫ S.assocInvApp x y z ◁ (T.hom ▷ S.assocApp x y z) ⊗≫ (S.assocCounitIso x y z).hom ⊗≫ 𝟙 _

variable {S x y z}

/-- A double passage of `x ⊗ y` past `z`, decomposed by two hexagon cells and trivialised factor by
factor. -/
def firstFactorsCell {bxz : S.tensorObj x z ⟶ S.tensorObj z x}
    {bzx : S.tensorObj z x ⟶ S.tensorObj x z} {byz : S.tensorObj y z ⟶ S.tensorObj z y}
    {bzy : S.tensorObj z y ⟶ S.tensorObj y z}
    {P : S.tensorObj (S.tensorObj x y) z ⟶ S.tensorObj z (S.tensorObj x y)}
    {Q : S.tensorObj z (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) z}
    (V : S.assocInvApp x y z ≫ P ≫ S.assocInvApp z x y ≅
      S.tensorHom (𝟙 x) byz ≫ S.assocInvApp x z y ≫ S.tensorHom bxz (𝟙 y))
    (R : S.assocApp z x y ≫ Q ≫ S.assocApp x y z ≅
      S.tensorHom bzx (𝟙 y) ≫ S.assocApp x z y ≫ S.tensorHom (𝟙 x) bzy)
    (tx : bxz ≫ bzx ≅ 𝟙 _) (ty : byz ≫ bzy ≅ 𝟙 _) :
    S.assocInvApp x y z ≫ (P ≫ Q) ≫ S.assocApp x y z ⟶ 𝟙 (S.tensorObj x (S.tensorObj y z)) :=
  𝟙 _ ⊗≫ (S.assocInvApp x y z ≫ P) ◁ ((S.assocCounitIso z x y).inv ▷ (Q ≫ S.assocApp x y z)) ⊗≫
    V.hom ▷ (S.assocApp z x y ≫ Q ≫ S.assocApp x y z) ⊗≫
    (S.tensorHom (𝟙 x) byz ≫ S.assocInvApp x z y ≫ S.tensorHom bxz (𝟙 y)) ◁ R.hom ⊗≫
    (S.tensorHom (𝟙 x) byz ≫ S.assocInvApp x z y) ◁
      (((rightComp bxz bzx y).inv ≫ rightMap₂ tx.hom y ≫ (S.tensorIdIso (S.tensorObj x z) y).hom) ▷
        (S.assocApp x z y ≫ S.tensorHom (𝟙 x) bzy)) ⊗≫
    S.tensorHom (𝟙 x) byz ◁ ((S.assocCounitIso x z y).hom ▷ S.tensorHom (𝟙 x) bzy) ⊗≫
    ((leftComp x byz bzy).inv ≫ leftMap₂ x ty.hom ≫ (S.tensorIdIso x (S.tensorObj y z)).hom) ⊗≫ 𝟙 _

variable {x' y' z' : M} {g : x ⟶ x'} {p : y ⟶ y'} {q : z ⟶ z'}
  {P : S.tensorObj (S.tensorObj x y) z ⟶ S.tensorObj z (S.tensorObj x y)}
  {Q : S.tensorObj z (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) z}
  {P' : S.tensorObj (S.tensorObj x' y') z' ⟶ S.tensorObj z' (S.tensorObj x' y')}
  {Q' : S.tensorObj z' (S.tensorObj x' y') ⟶ S.tensorObj (S.tensorObj x' y') z'}

/-- A trivialised double passage is natural if it is so between the associators. -/
theorem squareComm_of_firstTensorCell {N : S.tensorHom (S.tensorHom g p) q ≫ P' ≫ Q' ≅
      (P ≫ Q) ≫ S.tensorHom (S.tensorHom g p) q} {T : P ≫ Q ≅ 𝟙 _} {T' : P' ≫ Q' ≅ 𝟙 _}
    (h : SquareComm (pasteNat (S.assocInvNat g p q) (pasteNat N (S.assocNat g p q)))
      (idNat (S.tensorHom g (S.tensorHom p q))) (firstTensorCell S x y z T)
      (firstTensorCell S x' y' z' T')) :
    SquareComm N (idNat _) T.hom T'.hom := by
  have e (x y z : M) {P : S.tensorObj (S.tensorObj x y) z ⟶ S.tensorObj z (S.tensorObj x y)}
      {Q : S.tensorObj z (S.tensorObj x y) ⟶ S.tensorObj (S.tensorObj x y) z} (T : P ≫ Q ≅ 𝟙 _) :
      firstTensorCell S x y z T = S.assocInvApp x y z ◁ (T.hom ▷ S.assocApp x y z) ≫
        (whiskerLeftIso (S.assocInvApp x y z) (λ_ _) ≪≫ S.assocCounitIso x y z).hom := by
    simp [firstTensorCell, bicategoricalComp]
  rw [e, e] at h
  exact SquareComm.of_whiskerRight (S.assocNat g p q) (S.assocUnitIso x' y' z').symm <|
    SquareComm.of_whiskerLeft (S.assocInvNat g p q) (S.assocUnitIso x y z).symm <|
    SquareComm.of_comp_right ((SquareComm.whiskerLeft _ (SquareComm.leftUnitor_hom _)).comp
      (S.assocCounitIso_squareComm _ _ _)) h

variable {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
  {byz : S.tensorObj y z ⟶ S.tensorObj z y} {bzy : S.tensorObj z y ⟶ S.tensorObj y z}
  {bxz' : S.tensorObj x' z' ⟶ S.tensorObj z' x'} {bzx' : S.tensorObj z' x' ⟶ S.tensorObj x' z'}
  {byz' : S.tensorObj y' z' ⟶ S.tensorObj z' y'} {bzy' : S.tensorObj z' y' ⟶ S.tensorObj y' z'}
  {nP : S.tensorHom (S.tensorHom g p) q ≫ P' ≅ P ≫ S.tensorHom q (S.tensorHom g p)}
  {nQ : S.tensorHom q (S.tensorHom g p) ≫ Q' ≅ Q ≫ S.tensorHom (S.tensorHom g p) q}
  {nxz : S.tensorHom g q ≫ bxz' ≅ bxz ≫ S.tensorHom q g}
  {nzx : S.tensorHom q g ≫ bzx' ≅ bzx ≫ S.tensorHom g q}
  {nyz : S.tensorHom p q ≫ byz' ≅ byz ≫ S.tensorHom q p}
  {nzy : S.tensorHom q p ≫ bzy' ≅ bzy ≫ S.tensorHom p q}
  {tx : bxz ≫ bzx ≅ 𝟙 _} {ty : byz ≫ bzy ≅ 𝟙 _} {tx' : bxz' ≫ bzx' ≅ 𝟙 _}
  {ty' : byz' ≫ bzy' ≅ 𝟙 _}
  {V : S.assocInvApp x y z ≫ P ≫ S.assocInvApp z x y ≅
    S.tensorHom (𝟙 x) byz ≫ S.assocInvApp x z y ≫ S.tensorHom bxz (𝟙 y)}
  {V' : S.assocInvApp x' y' z' ≫ P' ≫ S.assocInvApp z' x' y' ≅
    S.tensorHom (𝟙 x') byz' ≫ S.assocInvApp x' z' y' ≫ S.tensorHom bxz' (𝟙 y')}
  {R : S.assocApp z x y ≫ Q ≫ S.assocApp x y z ≅
    S.tensorHom bzx (𝟙 y) ≫ S.assocApp x z y ≫ S.tensorHom (𝟙 x) bzy}
  {R' : S.assocApp z' x' y' ≫ Q' ≫ S.assocApp x' y' z' ≅
    S.tensorHom bzx' (𝟙 y') ≫ S.assocApp x' z' y' ≫ S.tensorHom (𝟙 x') bzy'}

/-- Trivialisations at two factors give one at the tensor product. -/
theorem exists_firstTensorCell_eq
    (V : S.assocInvApp x y z ≫ P ≫ S.assocInvApp z x y ≅
      S.tensorHom (𝟙 x) byz ≫ S.assocInvApp x z y ≫ S.tensorHom bxz (𝟙 y))
    (R : S.assocApp z x y ≫ Q ≫ S.assocApp x y z ≅
      S.tensorHom bzx (𝟙 y) ≫ S.assocApp x z y ≫ S.tensorHom (𝟙 x) bzy)
    (tx : bxz ≫ bzx ≅ 𝟙 _) (ty : byz ≫ bzy ≅ 𝟙 _) :
    ∃ T : P ≫ Q ≅ 𝟙 _, firstTensorCell S x y z T = firstFactorsCell V R tx ty := by
  have h₁ : IsIso (leftMap₂ (S := S) x ty.hom) := ((tensorLeftBy S x).map₂Iso ty).isIso_hom
  have h₂ : IsIso (rightMap₂ (S := S) tx.hom y) := ((tensorRightBy S y).map₂Iso tx).isIso_hom
  have : IsIso (firstFactorsCell V R tx ty) := by
    unfold firstFactorsCell bicategoricalComp
    infer_instance
  let i := whiskerLeftIso (S.assocInvApp x y z) (λ_ (S.assocApp x y z)) ≪≫ S.assocCounitIso x y z
  obtain ⟨K, hK⟩ := (whiskerLeftIsoEquiv (S.assocCounitIso x y z).symm
    (S.assocUnitIso x y z).symm _ _).surjective (asIso (firstFactorsCell V R tx ty) ≪≫ i.symm)
  obtain ⟨T, hT⟩ := (whiskerRightIsoEquiv (S.assocUnitIso x y z) (S.assocCounitIso x y z) _
    _).surjective K
  refine ⟨T, ?_⟩
  have h : S.assocInvApp x y z ◁ (T.hom ▷ S.assocApp x y z) = firstFactorsCell V R tx ty ≫ i.inv :=
    (congrArg (S.assocInvApp x y z ◁ ·) (congrArg Iso.hom hT)).trans (congrArg Iso.hom hK)
  have e : firstTensorCell S x y z T =
      S.assocInvApp x y z ◁ (T.hom ▷ S.assocApp x y z) ≫ i.hom := by
    simp [firstTensorCell, bicategoricalComp, i]
  rw [e, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A double passage trivialised factor by factor is natural. -/
theorem squareComm_firstFactorsCell
    (hV : SquareComm (pasteNat (S.assocInvNat g p q) (pasteNat nP (S.assocInvNat q g p)))
      (pasteNat (S.tensorNat (idNat g) nyz)
        (pasteNat (S.assocInvNat g q p) (S.tensorNat nxz (idNat p)))) V.hom V'.hom)
    (hR : SquareComm (pasteNat (S.assocNat q g p) (pasteNat nQ (S.assocNat g p q)))
      (pasteNat (S.tensorNat nzx (idNat p))
        (pasteNat (S.assocNat g q p) (S.tensorNat (idNat g) nzy))) R.hom R'.hom)
    (hx : SquareComm (pasteNat nxz nzx) (idNat _) tx.hom tx'.hom)
    (hy : SquareComm (pasteNat nyz nzy) (idNat _) ty.hom ty'.hom) :
    SquareComm (pasteNat (S.assocInvNat g p q) (pasteNat (pasteNat nP nQ) (S.assocNat g p q)))
      (idNat (S.tensorHom g (S.tensorHom p q))) (firstFactorsCell V R tx ty)
      (firstFactorsCell V' R' tx' ty') := by
  simp only [firstFactorsCell, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible exact squareComm_leftDouble _ hy
    | with_reducible exact squareComm_rightDouble _ hx
    | with_reducible exact hR
    | with_reducible exact hV
    | with_reducible exact S.assocCounitIso_squareComm _ _ _
    | with_reducible exact S.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight

end Cells

variable {C : MonoidalBicategory M} {W W' Y Y' : HalfBraided C}

/-- Trivialisations of the double half-braidings of `W` and of `W'` with `Y` are **pasted** to one
of that of `W ⊗ W'`. -/
def IsTensorTrivialisation (t : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _)
    (t' : W'.braiding.app Y.obj ≫ Y.braiding.app W'.obj ≅ 𝟙 _)
    (T : tensorFamily W.braiding.app W'.braiding.app Y.obj ≫
      Y.braiding.app (C.tensorObj W.obj W'.obj) ≅ 𝟙 _) : Prop :=
  firstTensorCell C.toTensorAssociator W.obj W'.obj Y.obj T =
    firstFactorsCell (hexagonCell W.braiding.app W'.braiding.app Y.obj)
      (Y.braiding.monoidality W.obj W'.obj) t t'

/-- Trivialisations of the double half-braidings of `W` and `W'` are pasted to one of that of
`W ⊗ W'`. -/
theorem exists_isTensorTrivialisation (t : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _)
    (t' : W'.braiding.app Y.obj ≫ Y.braiding.app W'.obj ≅ 𝟙 _) :
    ∃ T : tensorFamily W.braiding.app W'.braiding.app Y.obj ≫
      Y.braiding.app (C.tensorObj W.obj W'.obj) ≅ 𝟙 _, IsTensorTrivialisation t t' T :=
  exists_firstTensorCell_eq (hexagonCell W.braiding.app W'.braiding.app Y.obj)
    (Y.braiding.monoidality W.obj W'.obj) t t'

/-- Pasted trivialisations are natural if the given ones are. -/
theorem IsTensorTrivialisation.squareComm {σ : Y ⟶ Y'}
    {t : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _}
    {t' : W'.braiding.app Y.obj ≫ Y.braiding.app W'.obj ≅ 𝟙 _}
    {T : tensorFamily W.braiding.app W'.braiding.app Y.obj ≫
      Y.braiding.app (C.tensorObj W.obj W'.obj) ≅ 𝟙 _}
    {u : W.braiding.app Y'.obj ≫ Y'.braiding.app W.obj ≅ 𝟙 _}
    {u' : W'.braiding.app Y'.obj ≫ Y'.braiding.app W'.obj ≅ 𝟙 _}
    {V : tensorFamily W.braiding.app W'.braiding.app Y'.obj ≫
      Y'.braiding.app (C.tensorObj W.obj W'.obj) ≅ 𝟙 _}
    (hT : IsTensorTrivialisation t t' T) (hV : IsTensorTrivialisation u u' V)
    (ht : SquareComm (squareAfter W σ) (idNat _) t.hom u.hom)
    (ht' : SquareComm (squareAfter W' σ) (idNat _) t'.hom u'.hom) :
    SquareComm (pasteNat
        (tensorFamilySquares W.braiding.squares W'.braiding.squares (TwoHalfBraiding.Hom.hom σ))
        (TwoHalfBraiding.Hom.cell σ (C.tensorObj W.obj W'.obj))) (idNat _) T.hom V.hom := by
  have h := squareComm_firstFactorsCell (P := tensorFamily W.braiding.app W'.braiding.app Y.obj)
    (P' := tensorFamily W.braiding.app W'.braiding.app Y'.obj) (hexagonCell_squareComm _ _)
    (TwoHalfBraiding.Hom.monoidal σ W.obj W'.obj) ht ht'
  rw [← hT, ← hV] at h
  let i := C.tensorHomIso (C.tensorIdIso W.obj W'.obj) (Iso.refl (TwoHalfBraiding.Hom.hom σ))
  exact SquareComm.of_legsComm_iso i i ((legsComm_tensorFamilySquares _ _ _).pasteNat
    (LegsComm.inv (C.tensorHomIso (Iso.refl _) (C.tensorIdIso W.obj W'.obj).symm) i.symm
      (legsComm_cellAtTensor _ _ _))) (LegsComm.idNat _) (squareComm_of_firstTensorCell h)

end FurtherProofs.EmergentFermions

end
