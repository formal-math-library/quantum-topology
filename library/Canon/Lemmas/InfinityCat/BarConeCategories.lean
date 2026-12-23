import Canon.InfinityCat.PrLTensor
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge

/-!
# The infinity-categories of cones on the bar construction

A map from two cones on the shape of the bar construction to the operad of presentable
infinity-categories gives, by the products of the families, two cones of infinity-categories
on one diagram.  The shape is that of the next smaller universe, in which the infinity-categories
live, so that the diagrams have elements.

## Main definitions

* `InfinityCat.DeltaN.changeUniverse`: the shape in another universe.
* `InfinityCat.liftedNerveMap`: the map of a lifted nerve given by a functor.
* `InfinityCat.coneCategories P i`: the cone at the vertex `i` of infinity-categories.
* `InfinityCat.barCategories P`: their common diagram.
-/

universe v' u' w u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The shape of simplicial objects in another universe. -/
def DeltaN.changeUniverse (n : ℕ) : (DeltaN.{u} n)ᵒᵖ ⥤ (DeltaN.{u'} n)ᵒᵖ where
  obj X := op ⟨X.unop.down⟩
  map f := Quiver.Hom.op (show _ from f.unop)

/-- Changing the universe and back changes nothing. -/
theorem DeltaN.changeUniverse_comp (n : ℕ) :
    DeltaN.changeUniverse.{u', u} n ⋙ DeltaN.changeUniverse.{u, u'} n = 𝟭 _ :=
  rfl

/-- The map from a lifted nerve given by a functor. -/
def liftedNerveMap {A : Type u} [Category.{0} A] {B : Type (u + 1)} [Category.{0} B] (F : A ⥤ B) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve A) ⟶ nerve B where
  app _ := ↾fun x => (x.down ⋙ F : ComposableArrows B _)
  naturality _ _ _ := rfl

/-- A functor with an inverse gives an isomorphism of the lifted nerve with the nerve. -/
theorem isIso_liftedNerveMap {A : Type u} [Category.{0} A] {B : Type (u + 1)} [Category.{0} B]
    (F : A ⥤ B) (G : B ⥤ A) (hFG : F ⋙ G = 𝟭 A) (hGF : G ⋙ F = 𝟭 B) :
    IsIso (liftedNerveMap F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun d => (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun y => ?_⟩
  · refine ULift.ext _ _ ?_
    have key : ∀ z : ComposableArrows A d.unop.len, (z ⋙ F) ⋙ G = z := fun z =>
      (Functor.assoc z F G).trans (by rw [hFG, Functor.comp_id])
    exact (key _).symm.trans ((congrArg (fun z : ComposableArrows B d.unop.len => z ⋙ G) h).trans
      (key _))
  · let y' : ComposableArrows B d.unop.len := y
    exact ⟨⟨y' ⋙ G⟩, (Functor.assoc y' G F).trans (by rw [hGF, Functor.comp_id])⟩

/-- The lifted shape of the bar construction is the shape in the next universe. -/
theorem isIso_liftedNerveMap_changeUniverse :
    IsIso (liftedNerveMap (DeltaN.changeUniverse.{u + 1, u} 1)) :=
  isIso_liftedNerveMap _ (DeltaN.changeUniverse 1) (DeltaN.changeUniverse_comp 1)
    (DeltaN.changeUniverse_comp 1)

variable (P : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 2)) ⟶ PrLTensor.{w, u})

/-- The cone at the vertex `i`, in infinity-categories. -/
abbrev coneCategories (i : Fin 2) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} :=
  liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) ((Functor.const (Fin 1)).obj i)) ≫ P ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The common diagram of the two cones, in infinity-categories. -/
abbrev barCategories : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.inclLeft _ (Fin 1))) ≫ coneCategories P 1

/-- The two cones restrict to the same diagram. -/
theorem inclLeft_coneCategories (i : Fin 2) :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ≫
      coneCategories P i = barCategories P := by
  have key : ∀ j : Fin 2, Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙
      Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) ((Functor.const (Fin 1)).obj j) =
        DeltaN.changeUniverse 1 ⋙ Join.inclLeft _ (Fin 2) := fun j =>
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg ((P ≫ PrLTensor.inclusion ≫ CatInftyTimes.product).app d)
    (congrArg (fun F => (x.down : ComposableArrows _ _) ⋙ F) ((key i).trans (key 1).symm))

end InfinityCat
