/-
The endomorphisms of the unit of a monoidal bicategory are braided.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Canon.Lemmas.HigherFusion.FusionTwo.UnitConjugation

/-!
# The multiplication on the endomorphisms of the unit

For the unit object `I` of a monoidal bicategory the tensor product, carried to `I` along the
right unitor, is a monoidal functor of two variables on the endomorphisms of `I`, unital on both
sides once the two unitors of `I` are identified, as the argument of Eckmann and Hilton asks;
`HigherFusion.UnitBraiding.endSwapBraided` is the braiding that results.

## Main results

* `HigherFusion.UnitBraiding.mulFunctor`: the multiplication on the endomorphisms of `I`.
* `HigherFusion.UnitBraiding.mulLeftIso`, `HigherFusion.UnitBraiding.mulRightIso`: its units.
* `HigherFusion.UnitBraiding.mulLeftIso_comp`, `HigherFusion.UnitBraiding.mulRightIso_comp`:
  the units are monoidal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.UnitBraiding

variable {M : Type u} [Bicategory.{w, v} M]

/-- Two endomorphisms as an endomorphism in the product bicategory. -/
def pairFunctor (a b : M) : EndMonoidal a × EndMonoidal b ⥤ EndMonoidal ((a, b) : M × M) where
  obj p := p.1 ×ₘ p.2
  map η := η.1 ×ₘ η.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pairing of endomorphisms is strictly monoidal. -/
instance pairFunctorMonoidal (a b : M) : (pairFunctor a b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun f g h => Prod.ext
        (by simp [pairFunctor]) (by simp [pairFunctor])
      left_unitality := fun f => Prod.ext (by simp [pairFunctor]) (by simp [pairFunctor])
      right_unitality := fun f => Prod.ext (by simp [pairFunctor]) (by simp [pairFunctor]) }

variable {S : TensorAssociator M} (U : TensorUnit S)

/-- The right unitor at the unit object, as an equivalence from `I` to `I ⊗ I`. -/
def unitEquivalence : Bicategory.Equivalence U.unit (S.tensorObj U.unit U.unit) :=
  .mkOfAdjointifyCounit (U.rCounitIso U.unit).symm (U.rUnitIso U.unit)

/-- The tensor product on the endomorphisms of `I`, carried back to `I`. -/
def mulFunctor : EndMonoidal U.unit × EndMonoidal U.unit ⥤ EndMonoidal U.unit :=
  pairFunctor U.unit U.unit ⋙ S.tensor.endFunctor (U.unit, U.unit) ⋙
    (unitEquivalence U).endFunctor

instance mulFunctorMonoidal : (mulFunctor U).Monoidal := by
  unfold mulFunctor
  infer_instance

/-- The pseudofunctor `A ↦ A ⊗ I`. -/
abbrev rightTensorUnit : M ⥤ᵖ M :=
  (Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor

/-- The pseudofunctor `A ↦ I ⊗ A`. -/
abbrev leftTensorUnit : M ⥤ᵖ M :=
  (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor

/-- The square of the right unitor at an endomorphism of `I`. -/
def rightSquare (f : U.unit ⟶ U.unit) :
    (rightTensorUnit U).map f ≫ U.rApp U.unit ≅ U.rApp U.unit ≫ f :=
  U.rightUnitor.hom.naturality f

/-- The square of the left unitor at an endomorphism of `I`, read on the right unitor. -/
def leftSquare (θ : U.lApp U.unit ≅ U.rApp U.unit) (f : U.unit ⟶ U.unit) :
    (leftTensorUnit U).map f ≫ U.rApp U.unit ≅ U.rApp U.unit ≫ f :=
  Conjugation.reindexSquare (leftTensorUnit U) θ (fun h => U.leftUnitor.hom.naturality h) f

/-- The multiplication by the unit on the right is the identity. -/
def mulLeftIso (f : EndMonoidal U.unit) :
    (mulFunctor U).obj (f, MonoidalCategoryStruct.tensorUnit _) ≅ f :=
  Conjugation.compareIso (rightTensorUnit U) (unitEquivalence U) (rightSquare U) f

/-- The multiplication by the unit on the left is the identity. -/
def mulRightIso (θ : U.lApp U.unit ≅ U.rApp U.unit) (f : EndMonoidal U.unit) :
    (mulFunctor U).obj (MonoidalCategoryStruct.tensorUnit _, f) ≅ f :=
  Conjugation.compareIso (leftTensorUnit U) (unitEquivalence U) (leftSquare U θ) f

theorem rightSquare_naturality {f f' : U.unit ⟶ U.unit} (η : f ⟶ f') :
    (rightTensorUnit U).map₂ η ▷ U.rApp U.unit ≫ (rightSquare U f').hom =
      (rightSquare U f).hom ≫ U.rApp U.unit ◁ η :=
  U.rightUnitor.hom.naturality_naturality η

theorem leftSquare_naturality (θ : U.lApp U.unit ≅ U.rApp U.unit) {f f' : U.unit ⟶ U.unit}
    (η : f ⟶ f') :
    (leftTensorUnit U).map₂ η ▷ U.rApp U.unit ≫ (leftSquare U θ f').hom =
      (leftSquare U θ f).hom ≫ U.rApp U.unit ◁ η :=
  Conjugation.reindexSquare_naturality (leftTensorUnit U) θ
    (fun h => U.leftUnitor.hom.naturality h)
    (fun η => U.leftUnitor.hom.naturality_naturality η) η

theorem rightSquare_comp (f g : U.unit ⟶ U.unit) :
    (rightSquare U (f ≫ g)).hom =
      ((rightTensorUnit U).mapComp f g).hom ▷ U.rApp U.unit ≫ (α_ _ _ _).hom ≫
        (rightTensorUnit U).map f ◁ (rightSquare U g).hom ≫ (α_ _ _ _).inv ≫
          (rightSquare U f).hom ▷ g ≫ (α_ _ _ _).hom := by
  refine Eq.trans ?_ (U.rightUnitor.hom.naturality_comp f g)
  symm
  exact (congrArg ((rightSquare U (f ≫ g)).hom ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)

theorem leftSquare_comp (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit) :
    (leftSquare U θ (f ≫ g)).hom =
      ((leftTensorUnit U).mapComp f g).hom ▷ U.rApp U.unit ≫ (α_ _ _ _).hom ≫
        (leftTensorUnit U).map f ◁ (leftSquare U θ g).hom ≫ (α_ _ _ _).inv ≫
          (leftSquare U θ f).hom ▷ g ≫ (α_ _ _ _).hom := by
  refine Conjugation.reindexSquare_comp (leftTensorUnit U) θ
    (fun h => U.leftUnitor.hom.naturality h) (fun f g => ?_) f g
  refine Eq.trans ?_ (U.leftUnitor.hom.naturality_comp f g)
  symm
  exact (congrArg ((U.leftUnitor.hom.naturality (f ≫ g)).hom ≫ ·)
    (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)

/-- The composition constraint of the multiplication, followed by the image of a pair of
2-morphisms: conjugation, then the composition constraint of the tensor product. -/
theorem mul_μ (p q : EndMonoidal U.unit × EndMonoidal U.unit)
    {h : (U.unit, U.unit) ⟶ (U.unit, U.unit)}
    (η : (p.1 ≫ q.1) ×ₘ (p.2 ≫ q.2) ⟶ h) :
    Functor.LaxMonoidal.μ (mulFunctor U) p q ≫ (mulFunctor U).map (Y := (h.1, h.2)) (η.1 ×ₘ η.2) =
      ((unitEquivalence U).endFunctorCompIso (S.tensorHom p.1 p.2) (S.tensorHom q.1 q.2)).hom ≫
        (unitEquivalence U).hom ◁ ((S.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ≫
          S.tensor.map₂ η) ▷ (unitEquivalence U).inv := by
  have h₁ : Functor.LaxMonoidal.μ (mulFunctor U) p q =
      (((unitEquivalence U).endFunctorCompIso (S.tensorHom p.1 p.2) (S.tensorHom q.1 q.2)).hom ≫
        (unitEquivalence U).hom ◁ (S.tensor.mapComp (p.1 ×ₘ p.2) (q.1 ×ₘ q.2)).inv ▷
          (unitEquivalence U).inv) ≫
        (unitEquivalence U).hom ◁ S.tensor.map₂ (𝟙 ((p.1 ×ₘ p.2) ≫ (q.1 ×ₘ q.2))) ▷
          (unitEquivalence U).inv := rfl
  rw [h₁, S.tensor.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.assoc _ _ _)

/-- The first unit of the multiplication is natural. -/
theorem mulLeftIso_naturality {f f' : EndMonoidal U.unit} (η : f ⟶ f') :
    (mulFunctor U).map (η ×ₘ 𝟙 (MonoidalCategoryStruct.tensorUnit (EndMonoidal U.unit))) ≫
        (mulLeftIso U f').hom = (mulLeftIso U f).hom ≫ η :=
  Conjugation.compareIso_naturality (rightTensorUnit U) (unitEquivalence U)
    (rightSquare U) (rightSquare_naturality U) η

/-- The second unit of the multiplication is natural. -/
theorem mulRightIso_naturality (θ : U.lApp U.unit ≅ U.rApp U.unit) {f f' : EndMonoidal U.unit}
    (η : f ⟶ f') :
    (mulFunctor U).map (𝟙 (MonoidalCategoryStruct.tensorUnit (EndMonoidal U.unit)) ×ₘ η) ≫
        (mulRightIso U θ f').hom = (mulRightIso U θ f).hom ≫ η :=
  Conjugation.compareIso_naturality (leftTensorUnit U) (unitEquivalence U)
    (leftSquare U θ) (leftSquare_naturality U θ) η

/-- The first unit of the multiplication is monoidal. -/
theorem mulLeftIso_comp (f g : EndMonoidal U.unit) :
    Functor.LaxMonoidal.μ (mulFunctor U) (f, MonoidalCategoryStruct.tensorUnit _)
          (g, MonoidalCategoryStruct.tensorUnit _) ≫
        (mulFunctor U).map (Y := (f ≫ g, 𝟙 U.unit)) (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 U.unit)).hom) ≫
          (mulLeftIso U (f ≫ g)).hom =
      MonoidalCategoryStruct.tensorHom (mulLeftIso U f).hom (mulLeftIso U g).hom := by
  refine Eq.trans ?_ ((Conjugation.compareIso_comp (rightTensorUnit U) (unitEquivalence U)
    (rightSquare U) (rightSquare_comp U) f g).trans (MonoidalCategory.tensorHom_def _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  exact mul_μ U (f, MonoidalCategoryStruct.tensorUnit _)
    (g, MonoidalCategoryStruct.tensorUnit _) (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 U.unit)).hom)

/-- The second unit of the multiplication is monoidal. -/
theorem mulRightIso_comp (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : EndMonoidal U.unit) :
    Functor.LaxMonoidal.μ (mulFunctor U) (MonoidalCategoryStruct.tensorUnit _, f)
          (MonoidalCategoryStruct.tensorUnit _, g) ≫
        (mulFunctor U).map (Y := (𝟙 U.unit, f ≫ g)) ((λ_ (𝟙 U.unit)).hom ×ₘ 𝟙 (f ≫ g)) ≫
          (mulRightIso U θ (f ≫ g)).hom =
      MonoidalCategoryStruct.tensorHom (mulRightIso U θ f).hom (mulRightIso U θ g).hom := by
  refine Eq.trans ?_ ((Conjugation.compareIso_comp (leftTensorUnit U) (unitEquivalence U)
    (leftSquare U θ) (leftSquare_comp U θ) f g).trans (MonoidalCategory.tensorHom_def _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  exact (mul_μ U (MonoidalCategoryStruct.tensorUnit _, f)
    (MonoidalCategoryStruct.tensorUnit _, g) ((λ_ (𝟙 U.unit)).hom ×ₘ 𝟙 (f ≫ g))).trans (by
      rw [show (λ_ (𝟙 U.unit)).hom = (ρ_ (𝟙 U.unit)).hom from unitors_equal]
      rfl)

end HigherFusion.UnitBraiding
