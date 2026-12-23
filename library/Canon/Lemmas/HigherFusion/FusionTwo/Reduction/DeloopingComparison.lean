/-
The delooping of a braided category mapped into a monoidal bicategory, and its tensor comparison.
-/
import Canon.HigherFusion.BraidedDelooping
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingComparisonValues
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso

/-!
# The tensor comparison out of a delooping

A monoidal functor `Φ` from `B` to the endomorphisms of the unit `I` of a monoidal bicategory is
a pseudofunctor from the one-object bicategory of `B`. When `Φ` carries the braiding of `B` to
`endSwap`, the right unitor of `I` makes it commute with the two tensor products.

## Main definitions and results

* `HigherFusion.Reduction.pointFunctor`: the pseudofunctor.
* `HigherFusion.Reduction.pointComparison`: the tensor comparison.
* `HigherFusion.Reduction.isEquivalence_pointComparison`: it is an equivalence.
-/

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory HigherFusion.UnitBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {D : Type u} [Bicategory.{w, v} D] {B : Type u'} [Category.{v'} B] [MonoidalCategory B]

/-- A monoidal functor to the endomorphisms of a point as a pseudofunctor out of the one-object
bicategory. -/
def pointFunctor {o : D} (Φ : B ⥤ EndMonoidal o) [Φ.Monoidal] : MonoidalSingleObj B ⥤ᵖ D where
  obj _ := o
  map X := Φ.obj X
  map₂ η := Φ.map η
  map₂_id X := Φ.map_id X
  map₂_comp η θ := Φ.map_comp η θ
  mapId _ := (Functor.Monoidal.εIso Φ).symm
  mapComp X Y := (Functor.Monoidal.μIso Φ X Y).symm
  map₂_whisker_left X _ _ η := Functor.Monoidal.map_whiskerLeft Φ (X : B) η
  map₂_whisker_right η Y := Functor.Monoidal.map_whiskerRight Φ η (Y : B)
  map₂_associator X Y Z := Functor.Monoidal.map_associator Φ (X : B) Y Z
  map₂_left_unitor X := Functor.Monoidal.map_leftUnitor Φ (X : B)
  map₂_right_unitor X := Functor.Monoidal.map_rightUnitor Φ (X : B)

variable {S : TensorAssociator D} (U : TensorUnit S) (θ : U.lApp U.unit ≅ U.rApp U.unit)
  (Φ : B ⥤ EndMonoidal U.unit) [Φ.Monoidal]

/-- The cell of the comparison: `Φ X` on the left factor and `Φ Y` on the right are
`Φ (X ⊗ Y)`. -/
def pointCell (X Y : B) :
    S.tensorHom (Φ.obj X) (Φ.obj Y) ≫ U.rApp U.unit ≅ U.rApp U.unit ≫ Φ.obj (X ⊗ Y) :=
  (U.endTensorLeftFirst θ (Φ.obj X) (Φ.obj Y)).symm ≪≫
    whiskerLeftIso (U.rApp U.unit) (Functor.Monoidal.μIso Φ X Y)

/-- The value of the cell. -/
theorem squareValue_pointCell (X Y : B) :
    squareValue (unitEquivalence U) (pointCell U θ Φ X Y).hom =
      ((mulUnits U θ).comparison (Φ.obj X) (Φ.obj Y)).inv ≫ μ Φ X Y :=
  (squareValue_comp_right (unitEquivalence U) (U.endTensorLeftFirst θ (Φ.obj X) (Φ.obj Y)).inv
    (μ Φ X Y)).trans (congrArg (· ≫ _) (comparison_leftFirstIso U θ _ _).symm)

/-- The composition constraint of the tensor product, conjugated to the unit. -/
theorem conjugate_mapComp (p q : EndMonoidal U.unit × EndMonoidal U.unit) :
    δ (mulFunctor U) p q =
      (unitEquivalence U).hom ◁ (S.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).hom ▷
          (unitEquivalence U).inv ≫
        ((unitEquivalence U).endFunctorCompIso (S.tensorHom p.1 p.2)
          (S.tensorHom q.1 q.2)).inv := by
  have h := mul_μ U p q (η := 𝟙 _)
  refine (cancel_mono (μ (mulFunctor U) p q)).1
    ((Functor.Monoidal.δ_μ _ _ _).trans (Eq.symm ?_))
  refine (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    ((mulFunctor U).map_id _).symm).trans h))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_)
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans ((congrArg
    (Bicategory.whiskerLeft (unitEquivalence U).hom) ?_).trans (Bicategory.whiskerLeft_id _ _))
  refine (Bicategory.comp_whiskerRight _ _ _).symm.trans ((congrArg
    (fun m => Bicategory.whiskerRight m (unitEquivalence U).inv) ?_).trans
      (Bicategory.id_whiskerRight _ _))
  exact (congrArg (fun m => _ ≫ _ ≫ m) (S.tensor.map₂_id _)).trans
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Iso.hom_inv_id _))

/-- The identity constraint of the tensor product, conjugated to the unit. -/
theorem conjugate_mapId :
    η (mulFunctor U) =
      (unitEquivalence U).hom ◁ (S.tensor.mapId (U.unit, U.unit)).hom ▷ (unitEquivalence U).inv ≫
        (unitEquivalence U).hom ◁ (Bicategory.leftUnitor (unitEquivalence U).inv).hom ≫
          (unitEquivalence U).unit.inv := by
  have hε : ε (mulFunctor U) =
      ((unitEquivalence U).unit.hom ≫ (unitEquivalence U).hom ◁
          (Bicategory.leftUnitor (unitEquivalence U).inv).inv) ≫
        (unitEquivalence U).hom ◁ (S.tensor.mapId (U.unit, U.unit)).inv ▷
          (unitEquivalence U).inv := by
    refine Eq.trans ?_ (Category.comp_id _)
    exact congrArg (_ ≫ ·) ((mulFunctor U).map_id _)
  refine (cancel_mono (ε (mulFunctor U))).1 ((Functor.Monoidal.η_ε _).trans (Eq.symm ?_))
  refine ((congrArg (_ ≫ ·) hε).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans
        (Bicategory.whiskerLeft_hom_inv_assoc _ _ _)))).trans ?_))))
  refine (Bicategory.whiskerLeft_comp _ _ _).symm.trans ((congrArg
    (Bicategory.whiskerLeft (unitEquivalence U).hom) ?_).trans (Bicategory.whiskerLeft_id _ _))
  exact (Bicategory.comp_whiskerRight _ _ _).symm.trans ((congrArg
    (fun m => Bicategory.whiskerRight m (unitEquivalence U).inv) (Iso.hom_inv_id _)).trans
      (Bicategory.id_whiskerRight _ _))

/-- The cells are natural. -/
theorem pointCell_naturality {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    Bicategory.whiskerRight (S.tensor.map₂ (Φ.map f ×ₘ Φ.map g)) (U.rApp U.unit) ≫
        (pointCell U θ Φ X' Y').hom =
      (pointCell U θ Φ X Y).hom ≫
        Bicategory.whiskerLeft (U.rApp U.unit) (Φ.map (f ⊗ₘ g)) := by
  refine squareValue_injective (unitEquivalence U) ?_
  refine (squareValue_comp_left (unitEquivalence U) _ _).trans
    (Eq.trans ?_ (squareValue_comp_right (unitEquivalence U) _ _).symm)
  refine (congrArg (_ ≫ ·) (squareValue_pointCell U θ Φ X' Y')).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (squareValue_pointCell U θ Φ X Y)).symm)
  change (mulFunctor U).map (Φ.map f ×ₘ Φ.map g) ≫ _ ≫ _ = _
  have h := comparison_inv_naturality U θ (Φ.map f) (Φ.map g)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (μ_natural Φ f g)).trans
      (Category.assoc _ _ _).symm)))

/-- The cell at the units. -/
theorem pointCell_id :
    (pointCell U θ Φ (𝟙_ B) (𝟙_ B)).hom ≫ Bicategory.whiskerLeft (U.rApp U.unit)
        (Φ.map (MonoidalCategoryStruct.leftUnitor (𝟙_ B)).hom ≫ η Φ) =
      Bicategory.whiskerRight (S.tensor.map₂ (η Φ ×ₘ η Φ) ≫
          (S.tensor.mapId (U.unit, U.unit)).hom) (U.rApp U.unit) ≫
        (Bicategory.leftUnitor (U.rApp U.unit)).hom ≫
          (Bicategory.rightUnitor (U.rApp U.unit)).inv := by
  refine squareValue_injective (unitEquivalence U) ?_
  refine (squareValue_comp_right (unitEquivalence U) _ _).trans
    (Eq.trans ?_ (squareValue_comp_left (unitEquivalence U) _ _).symm)
  refine (congrArg (· ≫ _) (squareValue_pointCell U θ Φ _ _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (squareValue_unitors (unitEquivalence U))).symm)
  have hm : μ Φ (𝟙_ B) (𝟙_ B) ≫ Φ.map (MonoidalCategoryStruct.leftUnitor (𝟙_ B)).hom ≫ η Φ =
      (η Φ ⊗ₘ η Φ) ≫ (MonoidalCategoryStruct.leftUnitor (𝟙_ (EndMonoidal U.unit))).hom := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality,
      Functor.LaxMonoidal.left_unitality Φ (𝟙_ B)]
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Functor.Monoidal.η_ε, MonoidalCategory.id_whiskerRight, Category.id_comp]
  refine Eq.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (comparison_inv_naturality U θ (η Φ) (η Φ)).symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (comparison_inv_unit U θ))))))) ?_
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact ((congrArg (_ ≫ ·) (conjugate_mapId U))).trans (Category.assoc _ _ _).symm

variable [BraidedCategory B]
  (hβ : ∀ X Y : B, μ Φ X Y ≫ Φ.map (β_ X Y).hom =
    (U.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X)

include hβ

/-- The cell at composites. -/
theorem pointCell_comp (X₁ X₂ Y₁ Y₂ : B) :
    (pointCell U θ Φ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ Bicategory.whiskerLeft (U.rApp U.unit)
        (Φ.map (tensorμ X₁ X₂ Y₁ Y₂) ≫ δ Φ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)) =
      Bicategory.whiskerRight (S.tensor.map₂ (δ Φ X₁ X₂ ×ₘ δ Φ Y₁ Y₂) ≫
          (S.tensor.mapComp (Φ.obj X₁ ×ₘ Φ.obj Y₁) (Φ.obj X₂ ×ₘ Φ.obj Y₂)).hom)
            (U.rApp U.unit) ≫
        (Bicategory.associator _ _ _).hom ≫
          Bicategory.whiskerLeft (S.tensorHom (Φ.obj X₁) (Φ.obj Y₁))
            (pointCell U θ Φ X₂ Y₂).hom ≫
          (Bicategory.associator _ _ _).inv ≫
          Bicategory.whiskerRight (pointCell U θ Φ X₁ Y₁).hom (Φ.obj (X₂ ⊗ Y₂)) ≫
          (Bicategory.associator _ _ _).hom := by
  refine squareValue_injective (unitEquivalence U) ?_
  refine (squareValue_comp_right (unitEquivalence U) _ _).trans
    (Eq.trans ?_ (squareValue_comp_left (unitEquivalence U) _ _).symm)
  refine (congrArg (· ≫ _) (squareValue_pointCell U θ Φ _ _)).trans ?_
  let := endSwapBraided U θ
  let : Φ.Braided := { braided := hβ }
  have hpaste := (Iso.eq_inv_comp _).2 ((Conjugation.contract_squares (unitEquivalence U)
    (pointCell U θ Φ X₁ Y₁) (pointCell U θ Φ X₂ Y₂)).trans
      (MonoidalCategory.tensorHom_def (C := EndMonoidal U.unit) _ _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hpaste).symm
  have hv : ∀ X Y, squareValue (unitEquivalence U) (pointCell U θ Φ X Y).hom =
      ((mulUnits U θ).comparison (Φ.obj X) (Φ.obj Y)).inv ≫ μ Φ X Y :=
    squareValue_pointCell U θ Φ
  refine Eq.trans ?_ (congrArg (fun m => _ ≫ _ ≫ m)
    (congrArg₂ MonoidalCategoryStruct.tensorHom (hv X₁ Y₁) (hv X₂ Y₂))).symm
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ _)
    (conjugate_mapComp U (Φ.obj X₁, Φ.obj Y₁) (Φ.obj X₂, Φ.obj Y₂)).symm))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (TensorCat.μ_map_tensorμ_δ Φ X₁ X₂ Y₁ Y₂)).trans ?_)
  have key : ((mulUnits U θ).comparison (Φ.obj (X₁ ⊗ X₂)) (Φ.obj (Y₁ ⊗ Y₂))).inv ≫
        (δ Φ X₁ X₂ ⊗ₘ δ Φ Y₁ Y₂) ≫
          tensorμ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj Y₁) (Φ.obj Y₂) ≫
            (μ Φ X₁ Y₁ ⊗ₘ μ Φ X₂ Y₂) =
      (mulFunctor U).map (δ Φ X₁ X₂ ×ₘ δ Φ Y₁ Y₂) ≫
        δ (mulFunctor U) (Φ.obj X₁, Φ.obj Y₁) (Φ.obj X₂, Φ.obj Y₂) ≫
          ((((mulUnits U θ).comparison (Φ.obj X₁) (Φ.obj Y₁)).inv ≫ μ Φ X₁ Y₁) ⊗ₘ
            (((mulUnits U θ).comparison (Φ.obj X₂) (Φ.obj Y₂)).inv ≫ μ Φ X₂ Y₂)) := by
    rw [← MonoidalCategory.tensorHom_comp_tensorHom,
      reassoc_of% δ_mulFunctor_comparison U θ (Φ.obj X₁) (Φ.obj Y₁) (Φ.obj X₂) (Φ.obj Y₂),
      ← reassoc_of% comparison_inv_naturality U θ (δ Φ X₁ X₂) (δ Φ Y₁ Y₂)]
  exact key

/-- The tensor comparison: the right unitor of the unit, with the cells as naturality. -/
def pointComparison :
    ((pointFunctor Φ).prod (pointFunctor Φ)).comp S.tensor ⟶
      (deloopTensor B).comp (pointFunctor Φ) where
  app _ := U.rApp U.unit
  naturality f := pointCell U θ Φ f.1 f.2
  naturality_naturality η := pointCell_naturality U θ Φ η.1 η.2
  naturality_id _ := pointCell_id U θ Φ
  naturality_comp f g := pointCell_comp U θ Φ hβ f.1 g.1 f.2 g.2

/-- The tensor comparison is an equivalence of homomorphisms. -/
theorem isEquivalence_pointComparison :
    Bicategory.IsEquivalence (pointComparison U θ Φ hβ) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ =>
    ⟨(unitEquivalence U).hom, ⟨U.rUnitIso U.unit |>.symm⟩, ⟨U.rCounitIso U.unit⟩⟩

end HigherFusion.Reduction

end
