/-
The braiding cell of the Drinfeld centre is natural.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic

/-!
# The braiding cell of the Drinfeld centre is natural

`braidingCell_squareComm`: for a half-braiding `h` of `a`, the cell `braidingCell` is natural in
the second braided object and in the object that is passed.  At identities of the second object
this gives `braidingCell_cellNatural`: the braiding of `(a, h)` with any `(c, l)` that has
naturality squares has natural cells, as a 1-morphism of the centre must.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {a c c' x x' : M}

/-- The monoidality cells of a half-braiding satisfy the modification law. -/
theorem TwoHalfBraiding.monoidality_squareComm (h : TwoHalfBraiding C a) {y y' : M}
    (g : x ⟶ x') (g' : y ⟶ y') :
    SquareComm
      (pasteNat (C.assocNat (𝟙 a) g g')
        (pasteNat (h.squares (C.tensorHom g g')) (C.assocNat g g' (𝟙 a))))
      (pasteNat (C.tensorNat (h.squares g) (idNat g'))
        (pasteNat (C.assocNat g (𝟙 a) g') (C.tensorNat (idNat g) (h.squares g'))))
      (h.monoidality x y).hom (h.monoidality x' y').hom :=
  h.monoidality_naturality g g'

/-- The inverse naturality cells of a half-braiding satisfy the modification law. -/
theorem TwoHalfBraiding.squares_inv_squareComm (h : TwoHalfBraiding C a) {u : c ⟶ c'}
    {v : x ⟶ x'} {f : c ⟶ x} {f' : c' ⟶ x'} (σ : u ≫ f' ≅ f ≫ v) :
    SquareComm (pasteNat (h.squares u) (C.tensorNat σ (idNat (𝟙 a))))
      (pasteNat (C.tensorNat (idNat (𝟙 a)) σ) (h.squares v))
      (h.squares f).inv (h.squares f').inv :=
  naturality_inv_squareComm h.braid σ

/-- The braiding cell is natural in the second braided object and in the object that is passed. -/
theorem braidingCell_squareComm (h : TwoHalfBraiding C a)
    {l : BraidFamily C.toTensorAssociator c} {l' : BraidFamily C.toTensorAssociator c'}
    {r : c ⟶ c'} {g : x ⟶ x'}
    (υ : C.tensorHom r g ≫ l' x' ≅ l x ≫ C.tensorHom g r) :
    SquareComm (pasteNat (C.tensorNat (h.squares r) (idNat g)) (tensorSquare υ (h.squares g)))
      (pasteNat (tensorSquare (h.squares g) υ) (C.tensorNat (idNat g) (h.squares r)))
      (braidingCell h.squares h.monoidality l x).hom
      (braidingCell h.squares h.monoidality l' x').hom := by
  simp only [braidingCell, tensorFamily, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact C.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact C.assocUnitIso_squareComm _ _ _
    | with_reducible exact C.assocCounitIso_squareComm _ _ _
    | with_reducible exact C.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact h.monoidality_squareComm _ _
    | with_reducible exact (h.monoidality_squareComm _ _).inv _ _
    | with_reducible exact h.squares_inv_squareComm _

/-- The braiding cell of a half-braided object is natural in the object that is passed. -/
theorem braidingCell_cellNatural (h : TwoHalfBraiding C a)
    {l : BraidFamily C.toTensorAssociator c} (o : FamilySquares C.toTensorAssociator l) :
    CellNatural (tensorFamilySquares h.squares o) (tensorFamilySquares o h.squares)
      (braidingCell h.squares h.monoidality l) := by
  intro x x' g
  have hid : LegsComm (h.squares (𝟙 c)) (idNat (h.app c)).symm (C.tensorIdIso a c).hom
      (C.tensorIdIso c a).hom := by
    have h₀ := legsComm_naturality_id h.braid c
    have e₁ : ((tensorLeftBy C.toTensorAssociator a).mapId c).hom = (C.tensorIdIso a c).hom := by
      refine Eq.trans (b := C.tensor.map₂ (𝟙 ((Bicategory.Prod.sectR a M).map (𝟙 c))) ≫
        (C.tensorIdIso a c).hom) rfl ?_
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    have e₂ : ((tensorRightBy C.toTensorAssociator a).mapId c).hom = (C.tensorIdIso c a).hom := by
      refine Eq.trans (b := C.tensor.map₂ (𝟙 ((Bicategory.Prod.sectL M a).map (𝟙 c))) ≫
        (C.tensorIdIso c a).hom) rfl ?_
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [← e₁, ← e₂]
    exact h₀
  exact (braidingCell_squareComm h (o g)).of_legsComm_iso
    (C.tensorHomIso (C.tensorIdIso a c) (Iso.refl g))
    (C.tensorHomIso (Iso.refl g) (C.tensorIdIso c a))
    ((legsComm_interchange _ g _ _ hid).pasteNat
      (legsComm_tensorFamilySquares o h.squares g))
    ((legsComm_tensorFamilySquares h.squares o g).pasteNat
      (legsComm_interchange' _ g _ _ hid))

end HigherFusion

end
