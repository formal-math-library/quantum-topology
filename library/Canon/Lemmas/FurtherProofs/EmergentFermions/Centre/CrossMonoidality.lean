/-
The monoidality of half-braidings is natural in the braided object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossPasting

/-!
# The first hexagonator of the centre

The first hexagonator of the Drinfeld centre is the monoidality of half-braidings. It is natural in
the objects that are passed, and for 1-morphisms of the centre in the braided object too.

## Main result

* `FurtherProofs.EmergentFermions.monoidality_crossSquare`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a a' : M}
  {h : BraidFamily S a} {h' : BraidFamily S a'}

/-- The unit comparison of a tensor product, after a tensor product of 1-morphisms. -/
theorem tensorHom_whiskerLeft_tensorIdIso {x x' y y' : M} (g : x ⟶ x') (g' : y ⟶ y') :
    S.tensorHom g g' ◁ (S.tensorIdIso x' y').inv ≫
        (tensorator S.tensor g (𝟙 x') g' (𝟙 y')).hom ≫
          S.tensor.map₂ ((ρ_ g).hom ×ₘ (ρ_ g').hom) = (ρ_ (S.tensorHom g g')).hom := by
  have h := S.tensor.map₂_right_unitor (g ×ₘ g')
  change _ ◁ _ ≫ (S.tensor.mapComp (g ×ₘ g') (𝟙 (x', y'))).inv ≫
    S.tensor.map₂ (ρ_ (g ×ₘ g')).hom = _
  rw [h, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
  simp [TensorAssociator.tensorIdIso]

/-- The square of a braiding at a tensor product of 1-morphisms, pasted from the cell at a tensor
product. -/
theorem legsComm_crossSquare_tensorHom (n : FamilySquares S h) {f : a ⟶ a'}
    (γ : CellOver S h h' f) {x x' y y' : M} (g : x ⟶ x') (g' : y ⟶ y') :
    LegsComm (sqVPaste (n (S.tensorHom g g')) (cellAtTensor γ x' y'))
      (crossSquare n γ (S.tensorHom g g'))
      ((tensorator S.tensor (𝟙 a) f (S.tensorHom g g') (S.tensorHom (𝟙 x') (𝟙 y'))).hom ≫
        S.tensor.map₂ ((λ_ f).hom ×ₘ ((tensorator S.tensor g (𝟙 x') g' (𝟙 y')).hom ≫
          S.tensor.map₂ ((ρ_ g).hom ×ₘ (ρ_ g').hom))))
      ((tensorator S.tensor (S.tensorHom g g') (S.tensorHom (𝟙 x') (𝟙 y')) (𝟙 a) f).hom ≫
        S.tensor.map₂ (((tensorator S.tensor g (𝟙 x') g' (𝟙 y')).hom ≫
          S.tensor.map₂ ((ρ_ g).hom ×ₘ (ρ_ g').hom)) ×ₘ (λ_ f).hom)) := by
  let i := S.tensorIdIso x' y'
  let s := whiskerLeftIso (S.tensorHom (𝟙 a) (S.tensorHom g g'))
    (S.tensorHomIso (Iso.refl f) i.symm)
  let t := whiskerLeftIso (S.tensorHom (S.tensorHom g g') (𝟙 a))
    (S.tensorHomIso i.symm (Iso.refl f))
  have hγ : LegsComm (sqVPaste (n (S.tensorHom g g')) (γ (S.tensorObj x' y')))
      (sqVPaste (n (S.tensorHom g g')) (cellAtTensor γ x' y')) s.hom t.hom := by
    have := (LegsComm.refl (n (S.tensorHom g g'))).sqVPaste (legsComm_cellAtTensor γ x' y')
    rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.id_comp] at this
    exact this
  have hd := (LegsComm.inv s t hγ).comp (legsComm_crossSquare n γ (S.tensorHom g g'))
  have hi := tensorHom_whiskerLeft_tensorIdIso (S := S) g g'
  convert hd using 1
  · rw [Iso.eq_inv_comp]
    refine (Category.assoc _ _ _).symm.trans
      ((eq_whisker (MonoidalHomomorphismData.whiskerLeft_tensorator _ _ _ _) _).trans ?_)
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
    refine congrArg (_ ≫ S.tensor.map₂ ·) (Prod.ext ?_ hi)
    simp
  · rw [Iso.eq_inv_comp]
    refine (Category.assoc _ _ _).symm.trans
      ((eq_whisker (MonoidalHomomorphismData.whiskerLeft_tensorator _ _ _ _) _).trans ?_)
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
    refine congrArg (_ ≫ S.tensor.map₂ ·) (Prod.ext hi ?_)
    simp

/-- An identity square pasted after the one of a 1-morphism is the latter, up to unitors. -/
theorem legsComm_idNat_sqVPaste_id {x y : M} (g : x ⟶ y) :
    LegsComm (sqVPaste (idNat g) (idNat (𝟙 y))) (idNat g) (ρ_ g).hom (ρ_ g).hom := by
  unfold LegsComm
  simp only [Bicategory.sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Monoidality cells that are natural in the objects that are passed commute with the squares of
the braiding at a monoidal cell. -/
theorem squareComm_crossSquare {n : FamilySquares S h} {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} {f : a ⟶ a'} {γ : CellOver S h h' f}
    (hγ : CellMonoidal R R' γ) {x x' y y' : M} {g : x ⟶ x'} {g' : y ⟶ y'}
    (hn : SquareComm
      (pasteNat (S.assocNat (𝟙 a) g g')
        (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g'))))
      (R x y).hom (R x' y').hom) :
    SquareComm
      (pasteNat (S.assocNat f g g')
        (pasteNat (crossSquare n γ (S.tensorHom g g')) (S.assocNat g g' f)))
      (pasteNat (S.tensorNat (crossSquare n γ g) (idNat g'))
        (pasteNat (S.assocNat g f g') (S.tensorNat (idNat g) (crossSquare n γ g'))))
      (R x y).hom (R' x' y').hom := by
  have h₂ : SquareComm
      (pasteNat (S.assocNat f (𝟙 x') (𝟙 y'))
        (pasteNat (cellAtTensor γ x' y') (S.assocNat (𝟙 x') (𝟙 y') f)))
      (pasteNat (S.tensorNat (γ x') (idNat (𝟙 y')))
        (pasteNat (S.assocNat (𝟙 x') f (𝟙 y')) (S.tensorNat (idNat (𝟙 x')) (γ y'))))
      (R x' y').hom (R' x' y').hom := hγ x' y'
  have hv := hn.sqVPaste h₂
  rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at hv
  have hA := legsComm_assocNat_comp (S := S) (λ_ f).hom (ρ_ g).hom (ρ_ g').hom
  have hC := legsComm_assocNat_comp (S := S) (ρ_ g).hom (ρ_ g').hom (λ_ f).hom
  have hM := legsComm_assocNat_comp (S := S) (ρ_ g).hom (λ_ f).hom (ρ_ g').hom
  have hN := LegsComm.comp (S.tensorNat_sqVPaste (n g) (γ x') (idNat g') (idNat (𝟙 y')))
    (S.tensorNat_legs (legsComm_crossSquare n γ g) (legsComm_idNat_sqVPaste_id g'))
  have hP := LegsComm.comp (S.tensorNat_sqVPaste (idNat g) (idNat (𝟙 x')) (n g') (γ y'))
    (S.tensorNat_legs (legsComm_idNat_sqVPaste_id g) (legsComm_crossSquare n γ g'))
  let r : S.tensorHom (S.tensorHom (𝟙 a) g) g' ≫ S.tensorHom (S.tensorHom f (𝟙 x')) (𝟙 y') ≅
      S.tensorHom (S.tensorHom f g) g' :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (λ_ _) (ρ_ _)) (ρ_ _)
  let t : S.tensorHom g (S.tensorHom g' (𝟙 a)) ≫ S.tensorHom (𝟙 x') (S.tensorHom (𝟙 y') f) ≅
      S.tensorHom g (S.tensorHom g' f) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ _) (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (ρ_ _) (λ_ _))
  exact hv.of_legsComm_iso r t
    (hA.pasteNat ((legsComm_crossSquare_tensorHom n γ g g').pasteNat hC))
    (LegsComm.pasteNat hN (hM.pasteNat hP))

/-- **The monoidality of half-braidings** is natural in the braided object too. -/
theorem monoidality_crossSquare {C : MonoidalBicategory M} {h : TwoHalfBraiding C a}
    {h' : TwoHalfBraiding C a'} (f : TwoHalfBraiding.Hom h h') {x x' y y' : M} (g : x ⟶ x')
    (g' : y ⟶ y') :
    SquareComm
      (pasteNat (C.assocNat f.hom g g')
        (pasteNat (crossSquare h.squares f.cell (C.tensorHom g g')) (C.assocNat g g' f.hom)))
      (pasteNat (C.tensorNat (crossSquare h.squares f.cell g) (idNat g'))
        (pasteNat (C.assocNat g f.hom g')
          (C.tensorNat (idNat g) (crossSquare h.squares f.cell g'))))
      (h.monoidality x y).hom (h'.monoidality x' y').hom :=
  squareComm_crossSquare f.monoidal (h.monoidality_naturality g g')

end FurtherProofs.EmergentFermions

end
