/-
The interchange isomorphism on the endomorphisms of the unit satisfies the laws of a braiding.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MultiplicationBraiding
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraiding

/-!
# The interchange of endomorphisms of the unit

`TensorUnit.endSwap θ f g : f ≫ g ≅ g ≫ f` is natural in both variables and satisfies both
hexagons, so it is a braiding on the endomorphisms of the unit: it is the commutation of the
multiplication of `HigherFusion.UnitBraiding` carried along its two units.

## Main results

* `HigherFusion.UnitBraiding.endSwapBraided`: the braided category whose braiding is `endSwap`.
* `HigherFusion.UnitBraiding.mulUnit_endSwap`: `endSwap` through the units of the multiplication.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.UnitBraiding

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : EndMonoidal U.unit)

/-- `endSwap` as the first reading on `I ⊗ I` followed by the inverse of the second. -/
theorem endSwap_eq :
    (U.endSwap θ f g).hom =
      ((λ_ (f ≫ g)).inv ≫ (U.rCounitIso U.unit).inv ▷ (f ≫ g) ≫ (α_ _ _ _).hom ≫
          U.rInvApp U.unit ◁ (U.endTensorLeftFirst θ f g).hom) ≫
        U.rInvApp U.unit ◁ (U.endTensorRightFirst θ f g).inv ≫ (α_ _ _ _).inv ≫
          (U.rCounitIso U.unit).hom ▷ (g ≫ f) ≫ (λ_ (g ≫ f)).hom := by
  simp [TensorUnit.endSwap]

/-- The inverse of the first reading: the tensorator, then the two squares. -/
theorem endTensorLeftFirst_inv :
    (U.endTensorLeftFirst θ f g).inv =
      ((S.tensor.mapComp (f ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ g)).symm ≪≫
          S.tensor.map₂Iso (Iso.prod (ρ_ f) (λ_ g))).inv ▷ U.rApp U.unit ≫
        (α_ _ _ _).hom ≫ S.tensorHom f (𝟙 U.unit) ◁ (leftSquare U θ g).hom ≫
          (α_ _ _ _).inv ≫ (rightSquare U f).hom ▷ g ≫ (α_ _ _ _).hom := by
  have hl : (θ.symm ▷ᵢ g ≪≫ (U.lNat g).symm ≪≫ S.tensorHom (𝟙 U.unit) g ◁ᵢ θ).inv =
      (leftSquare U θ g).hom :=
    Category.assoc _ _ _
  simp only [TensorUnit.endTensorLeftFirst, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact congrArg₂ (· ≫ ·) (congrArg (S.tensorHom f (𝟙 U.unit) ◁ ·) hl) rfl

/-- The first reading undoes the constraint of the multiplication at `(f, 𝟙)`, `(𝟙, g)`. -/
theorem mul_endTensorLeftFirst :
    Functor.LaxMonoidal.μ (mulFunctor U) (f, MonoidalCategoryStruct.tensorUnit _)
          (MonoidalCategoryStruct.tensorUnit _, g) ≫
        (mulFunctor U).map (Y := (f, g)) ((ρ_ f).hom ×ₘ (λ_ g).hom) ≫
        U.rInvApp U.unit ◁ (U.endTensorLeftFirst θ f g).inv ≫ (α_ _ _ _).inv ≫
          (U.rCounitIso U.unit).hom ▷ (f ≫ g) ≫ (λ_ (f ≫ g)).hom =
      MonoidalCategoryStruct.tensorHom (mulLeftIso U f).hom (mulRightIso U θ g).hom := by
  refine Eq.trans ?_ ((Conjugation.contract_squares (unitEquivalence U) (rightSquare U f)
    (leftSquare U θ g)).trans ?_)
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (mul_μ U (f, MonoidalCategoryStruct.tensorUnit _)
      (MonoidalCategoryStruct.tensorUnit _, g) ((ρ_ f).hom ×ₘ (λ_ g).hom))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U.rInvApp U.unit ◁ ·) ?_)
    refine (congrArg (_ ≫ ·) (endTensorLeftFirst_inv U θ f g)).trans ?_
    exact Bicategory.hom_inv_whiskerRight_assoc
      ((S.tensor.mapComp (f ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ g)).symm ≪≫
        S.tensor.map₂Iso (Iso.prod (ρ_ f) (λ_ g))) (U.rApp U.unit) _
  · exact (MonoidalCategory.tensorHom_def _ _).symm

/-- The inverse of the second reading: the tensorator, then the two squares. -/
theorem endTensorRightFirst_inv :
    (U.endTensorRightFirst θ f g).inv =
      ((S.tensor.mapComp (𝟙 U.unit ×ₘ g) (f ×ₘ 𝟙 U.unit)).symm ≪≫
          S.tensor.map₂Iso (Iso.prod (λ_ f) (ρ_ g))).inv ▷ U.rApp U.unit ≫
        (α_ _ _ _).hom ≫ S.tensorHom (𝟙 U.unit) g ◁ (rightSquare U f).hom ≫
          (α_ _ _ _).inv ≫ (leftSquare U θ g).hom ▷ f ≫ (α_ _ _ _).hom := by
  have hl : (θ.symm ▷ᵢ g ≪≫ (U.lNat g).symm ≪≫ S.tensorHom (𝟙 U.unit) g ◁ᵢ θ).inv =
      (leftSquare U θ g).hom :=
    Category.assoc _ _ _
  simp only [TensorUnit.endTensorRightFirst, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
  exact congrArg (fun m => m ▷ f ≫ (α_ _ _ _).hom) hl

/-- The second reading undoes the constraint of the multiplication at `(𝟙, f)`, `(g, 𝟙)`. -/
theorem mul_endTensorRightFirst :
    Functor.LaxMonoidal.μ (mulFunctor U) (MonoidalCategoryStruct.tensorUnit _, g)
          (f, MonoidalCategoryStruct.tensorUnit _) ≫
        (mulFunctor U).map (Y := (f, g)) ((λ_ f).hom ×ₘ (ρ_ g).hom) ≫
        U.rInvApp U.unit ◁ (U.endTensorRightFirst θ f g).inv ≫ (α_ _ _ _).inv ≫
          (U.rCounitIso U.unit).hom ▷ (g ≫ f) ≫ (λ_ (g ≫ f)).hom =
      MonoidalCategoryStruct.tensorHom (mulRightIso U θ g).hom (mulLeftIso U f).hom := by
  refine Eq.trans ?_ ((Conjugation.contract_squares (unitEquivalence U) (leftSquare U θ g)
    (rightSquare U f)).trans (MonoidalCategory.tensorHom_def _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (mul_μ U (MonoidalCategoryStruct.tensorUnit _, g)
    (f, MonoidalCategoryStruct.tensorUnit _) ((λ_ f).hom ×ₘ (ρ_ g).hom))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (U.rInvApp U.unit ◁ ·) ?_)
  refine (congrArg (_ ≫ ·) (endTensorRightFirst_inv U θ f g)).trans ?_
  exact Bicategory.hom_inv_whiskerRight_assoc
    ((S.tensor.mapComp (𝟙 U.unit ×ₘ g) (f ×ₘ 𝟙 U.unit)).symm ≪≫
      S.tensor.map₂Iso (Iso.prod (λ_ f) (ρ_ g))) (U.rApp U.unit) _

/-- `endSwap` through the two units is the commutation of the multiplication. -/
theorem mulUnit_endSwap :
    MonoidalCategoryStruct.tensorHom (mulLeftIso U f).hom (mulRightIso U θ g).hom ≫
        (U.endSwap θ f g).hom =
      (BraidedDualizability.ThreeCells.mappedCommutation (mulFunctor U)
          (BraidedDualizability.ThreeCells.sectionCommutation f g)).hom ≫
        MonoidalCategoryStruct.tensorHom (mulRightIso U θ g).hom (mulLeftIso U f).hom := by
  have hs : ((ρ_ f).hom ×ₘ (λ_ g).hom : (f ≫ 𝟙 U.unit, 𝟙 U.unit ≫ g) ⟶ (f, g)) =
      (BraidedDualizability.ThreeCells.sectionCommutation f g).hom ≫
        ((λ_ f).hom ×ₘ (ρ_ g).hom) := by
    ext
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))).symm
  rw [← mul_endTensorLeftFirst, ← mul_endTensorRightFirst, endSwap_eq]
  let P : f ≫ g ≅ U.rInvApp U.unit ≫ S.tensorHom f g ≫ U.rApp U.unit :=
    (λ_ (f ≫ g)).symm ≪≫ whiskerRightIso (U.rCounitIso U.unit).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (U.endTensorLeftFirst θ f g)
  have hP : U.rInvApp U.unit ◁ (U.endTensorLeftFirst θ f g).inv ≫ (α_ _ _ _).inv ≫
      (U.rCounitIso U.unit).hom ▷ (f ≫ g) ≫ (λ_ (f ≫ g)).hom = P.inv := by
    simp [P]
  have hP' : (λ_ (f ≫ g)).inv ≫ (U.rCounitIso U.unit).inv ▷ (f ≫ g) ≫ (α_ _ _ _).hom ≫
      U.rInvApp U.unit ◁ (U.endTensorLeftFirst θ f g).hom = P.hom := by
    simp [P]
  refine (congrArg₂ (fun x y => (_ ≫ (_ ≫ x)) ≫ (y ≫ _)) hP hP').trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (P.inv_hom_id_assoc _)))).trans ?_)
  simp only [BraidedDualizability.ThreeCells.mappedCommutation, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc,
    Functor.Monoidal.δ_μ_assoc]
  rw [← (mulFunctor U).map_comp_assoc]
  exact congrArg (_ ≫ ·) (congrArg (fun x => (mulFunctor U).map x ≫ _) hs)

/-- The endomorphisms of the unit with the interchange as braiding. -/
@[reducible]
def endSwapBraided : BraidedCategory (EndMonoidal U.unit) :=
  Multiplication.braided (mulFunctor U) (mulLeftIso U) (mulRightIso U θ)
    (fun f g => U.endSwap θ f g) (mulUnit_endSwap U θ) (mulLeftIso_naturality U)
    (mulRightIso_naturality U θ) (mulLeftIso_comp U) (mulRightIso_comp U θ)

/-- The braiding of `endSwapBraided` is `endSwap`. -/
theorem endSwapBraided_braiding :
    (endSwapBraided U θ).braiding f g = U.endSwap θ f g :=
  rfl

end HigherFusion.UnitBraiding
