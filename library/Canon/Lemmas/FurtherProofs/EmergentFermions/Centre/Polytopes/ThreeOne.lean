/-
The shuffle polytope of three half-braided objects past one.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.ThreeOne.CellMate
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.ThreeOne.Pasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.ThreeOne.PentagonMates
import Canon.Lemmas.FurtherProofs.EmergentFermions.OverBraiding

/-!
# The braiding of three half-braided objects with one

The half-braiding of a threefold tensor product passes an object in three steps, and the cell of
the associator compares the two ways to group them. So the two ways to compare the half-braiding of
the product with those of its factors agree.

## Main results

* `FurtherProofs.EmergentFermions.CentreLaws.shuffleThreeOne`: the law of the braiding of a
  product of three objects with one.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

namespace ThreeOne

/-- A 2-cell that cancels a pair of equivalences at each end, after a 2-cell to the composite. -/
theorem core_cancel {o₀ o₁ o₂ o₃ o₄ o₅ : C} {p' : o₁ ⟶ o₀} {p : o₀ ⟶ o₁} {k : o₁ ⟶ o₂}
    {c : o₂ ⟶ o₃} {h : o₃ ⟶ o₄} {l : o₄ ⟶ o₅} {l' : o₅ ⟶ o₄} {F : o₀ ⟶ o₅} (ε : p' ≫ p ⟶ 𝟙 o₁)
    (η : l ≫ l' ⟶ 𝟙 o₄) (e : F ⟶ p ≫ k ≫ c ≫ h ≫ l) :
    p' ◁ e ▷ l' ≫ (𝟙 _ ⊗≫ ε ▷ (k ≫ c ≫ h ≫ l ≫ l') ⊗≫ (k ≫ c ≫ h) ◁ η ⊗≫ 𝟙 (k ≫ c ≫ h)) =
      𝟙 _ ⊗≫ p' ◁ e ▷ l' ⊗≫ ε ▷ (k ≫ c ≫ h ≫ l ≫ l') ⊗≫ (k ≫ c ≫ h) ◁ η ⊗≫ 𝟙 _ := by
  bicategory

variable {a b : C} (h : BraidFamily MC.toTensorAssociator a)
  (k : BraidFamily MC.toTensorAssociator b) (x : C)

/-- The composite half-braiding of a tensor product, as five 1-morphisms. -/
def split : tensorFamily h k x ≅ MC.assocApp a b x ≫ MC.tensorHom (𝟙 a) (k x) ≫
    MC.assocInvApp a x b ≫ MC.tensorHom (h x) (𝟙 b) ≫ MC.assocApp x a b := Iso.refl _

/-- The second hexagonator cancels the outer associators of a composite half-braiding. -/
theorem hexagonCell_hom : (hexagonCell h k x).hom =
    𝟙 _ ⊗≫ MC.assocInvApp a b x ◁ (split h k x).hom ▷ MC.assocInvApp x a b ⊗≫
      (MC.assocCounitIso a b x).hom ▷ (MC.tensorHom (𝟙 a) (k x) ≫ MC.assocInvApp a x b ≫
        MC.tensorHom (h x) (𝟙 b) ≫ MC.assocApp x a b ≫ MC.assocInvApp x a b) ⊗≫
      (MC.tensorHom (𝟙 a) (k x) ≫ MC.assocInvApp a x b ≫ MC.tensorHom (h x) (𝟙 b)) ◁
        (MC.assocUnitIso x a b).inv ⊗≫ 𝟙 _ := by
  refine Eq.trans ?_ (core_cancel (MC.assocCounitIso a b x).hom (MC.assocUnitIso x a b).inv
    (split h k x).hom)
  change _ = MC.assocInvApp a b x ◁ 𝟙 (tensorFamily h k x) ▷ MC.assocInvApp x a b ≫
    (hexagonCell h k x).hom
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- Tensoring an invertible 2-morphism commutes with inverting it. -/
theorem tensorRightIso3_symm {p q r s q' r' : C} {x₁ : p ⟶ q} {x₂ : q ⟶ r} {x₃ : r ⟶ s}
    {y₁ : p ⟶ q'} {y₂ : q' ⟶ r'} {y₃ : r' ⟶ s} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (z : C) :
    (MC.tensorRightIso3 e.symm z).symm = MC.tensorRightIso3 e z := by
  ext
  simp [TensorAssociator.tensorRightIso3, TensorAssociator.tensorHomIso]

end ThreeOne

open ThreeOne

/-- **The shuffle polytope of three half-braided objects past one.** -/
theorem CentreLaws.shuffleThreeOne (L : CentreLaws MC) :
    L.hexagonators.ShuffleThreeOne L.pentagonator := fun X Y Z W => by
  let a := X.obj
  let b := Y.obj
  let c := Z.obj
  let x := W.obj
  let h := X.braiding.app
  let k := Y.braiding.app
  let l := Z.braiding.app
  have hδ := (crossSquare_id
      (h := L.tensorBraiding X.braiding (L.tensorBraiding Y.braiding Z.braiding))
      (h' := L.tensorBraiding (L.tensorBraiding X.braiding Y.braiding) Z.braiding)
      (TwoHalfBraiding.Hom.cell (L.assocInv.app ((X, Y), Z))) x).trans
    (cell_eq_mateSquare (MC.assocAdjunction a b c) (MC.assocUnitIso a b c) (MC.assocCounitIso a b c)
      rfl rfl (L.tensorAssociator.associator.unit.hom.as.app ((X, Y), Z)).2 x)
  have hm := core_cellMate (e₁' := MC.tensorHom (MC.assocInvApp a b c) (𝟙 x))
    (MC.pentagonator.app a b c x)
    ((MC.assocNat (𝟙 a) (𝟙 b) (l x)).symm ≪≫
      whiskerRightIso (MC.tensorHomIso (MC.tensorIdIso a b) (Iso.refl (l x))) _)
    (pentagonRightIso MC.pentagonator a b x c) (MC.assocNat (𝟙 a) (k x) (𝟙 c)).symm
    (pentagonLeftIso MC.pentagonator a x b c).symm
    (whiskerLeftIso _ (MC.tensorHomIso (Iso.refl (h x)) (MC.tensorIdIso b c).symm) ≪≫
      (MC.assocNat (h x) (𝟙 b) (𝟙 c)).symm)
    (MC.pentagonator.app x a b c).symm (MC.whiskerTensorRight (MC.assocCounitIso a b c).symm x).symm
    (MC.assocUnitIso a b (MC.tensorObj c x)) (MC.assocCounitIso a b (MC.tensorObj c x))
    (MC.assocAdjunction _ _ _).left_triangle
    (MC.assocUnitIso a b (MC.tensorObj x c)) (MC.assocCounitIso a b (MC.tensorObj x c))
    (MC.assocAdjunction _ _ _).left_triangle
    (MC.assocUnitIso a (MC.tensorObj b x) c) (MC.assocCounitIso a (MC.tensorObj b x) c)
    (MC.assocAdjunction _ _ _).left_triangle
    (MC.assocUnitIso a (MC.tensorObj x b) c) (MC.assocCounitIso a (MC.tensorObj x b) c)
    (MC.assocAdjunction _ _ _).left_triangle
    (MC.assocUnitIso (MC.tensorObj a x) b c) (MC.assocCounitIso (MC.tensorObj a x) b c)
    (MC.assocAdjunction _ _ _).left_triangle
    (MC.assocUnitIso (MC.tensorObj x a) b c) (MC.assocCounitIso (MC.tensorObj x a) b c)
    (MC.assocAdjunction _ _ _).left_triangle
    (MC.whiskerTensorLeft x (MC.assocUnitIso a b c)) (TwoTwo.leftSplit k l a x)
    (TwoTwo.rightSplit h k x c) (n := associatorCell MC.pentagonator h k l x) rfl
  rw [mateSquare_whiskerLeft, mateSquare_whiskerRight,
    ← TensorAssociator.assocInvNat_symm_eq_mateSquare,
    ← TensorAssociator.assocInvNat_symm_eq_mateSquare,
    ← TensorAssociator.assocInvNat_symm_eq_mateSquare] at hm
  refine Subtype.ext (core_polytope (mate₁ a b c x) (MC.assocInvNat (𝟙 a) (𝟙 b) (l x) ≪≫
      whiskerLeftIso _ (MC.tensorHomIso (MC.tensorIdIso a b) (Iso.refl _)))
    (mate₃ a b x c) (MC.assocInvNat (𝟙 a) (k x) (𝟙 c)) (mate₅ a x b c)
    (whiskerRightIso (MC.tensorHomIso (Iso.refl _) (MC.tensorIdIso b c).symm) _ ≪≫
      MC.assocInvNat (h x) (𝟙 b) (𝟙 c)) (mate₇ x a b c) (MC.pentagonator.conjApp a b c x)
    (MC.pentagonator.conjApp a b x c) (MC.pentagonator.conjApp a x b c)
    (MC.pentagonator.conjApp x a b c) (MC.assocCounitIso a (MC.tensorObj b c) x)
    (MC.whiskerTensorLeft a (MC.assocCounitIso b c x).symm).symm
    (MC.assocCounitIso (MC.tensorObj a b) c x)
    (MC.whiskerTensorRight (MC.assocCounitIso a b x).symm c).symm
    (MC.whiskerTensorLeft a (MC.assocUnitIso x b c))
    (MC.whiskerTensorRight (MC.assocUnitIso x a b) c) (MC.assocUnitIso x (MC.tensorObj a b) c)
    (MC.assocUnitIso x a (MC.tensorObj b c))
    (split h (tensorFamily k l) x) (TwoTwo.leftSplit k l a x) (split (tensorFamily h k) l x)
    (TwoTwo.rightSplit h k x c) (ψ₁ := hexagonCell (tensorFamily h k) l x)
    (ψ₂ := hexagonCell h (tensorFamily k l) x) (τ := MC.tensorLeftIso3 a (hexagonCell k l x))
    (ω := (MC.tensorRightIso3 (hexagonCell h k x).symm c).symm)
    (mate₁_conjApp a b c x) (mate₃_conjApp a b x c) (mate₅_conjApp a x b c)
    (mate₇_conjApp x a b c) ((congrArg Iso.inv hδ).trans hm)
    (hexagonCell_hom (tensorFamily h k) l x) (hexagonCell_hom h (tensorFamily k l) x)
    (TwoTwo.tensorLeftIso3_hexagonCell k l a x)
    ((congrArg Iso.hom (tensorRightIso3_symm _ c)).trans
      (TwoTwo.tensorRightIso3_hexagonCell h k x c)))

end FurtherProofs.EmergentFermions

end
