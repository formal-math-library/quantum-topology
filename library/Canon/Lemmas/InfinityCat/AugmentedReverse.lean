import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite

/-!
# Augmented simplices read backwards

An augmented cosimplicial object is recovered from its opposite, an augmented simplicial object,
by reading augmented simplices backwards.

## Main results

* `InfinityCat.augmentedReverse_oppositeAugmentedObject`: the object is recovered.
* `InfinityCat.augmentedReverse_augmentedSimplicialPower`: the same for powers of a functor.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

private theorem map_heq_of_eq {A B : Type*} [Preorder A] [Category* B] (G : A ⥤ B) {a b a' b' : A}
    (f : a ⟶ b) (f' : a' ⟶ b') (ha : a = a') (hb : b = b') : HEq (G.map f) (G.map f') := by
  subst ha hb
  rw [Subsingleton.elim f f']

/-- The augmented simplices read backwards. -/
def augmentedReverse : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶
    (nerve (AsSmall.{u} AugmentedSimplexCategoryᵒᵖ)).op :=
  nerveReverseAlong (AsSmall.down ⋙ opOp _ ⋙ AsSmall.up.op)

/-- An augmented cosimplicial object is its opposite read backwards. -/
theorem augmentedReverse_oppositeAugmentedObject {D : SSet.{u}}
    (X : nerve (AsSmall.{u} AugmentedSimplexCategory) ⟶ D) :
    augmentedReverse ≫ opFunctor.map (oppositeAugmentedObject X) ≫
      opFunctorCompOpFunctorIso.hom.app D = X := by
  ext m σ
  refine congrArg (X.app m) (CategoryTheory.Functor.hext (fun i => ?_) fun i j g => ?_)
  · exact congrArg σ.obj (Fin.rev_rev i)
  · exact map_heq_of_eq σ _ g (Fin.rev_rev i) (Fin.rev_rev j)

/-- The augmented simplices of finite sets, read backwards. -/
theorem augmentedReverse_nerveMap : augmentedReverse.{u} ≫ opFunctor.map
      (nerveMap (AsSmall.down ⋙ augmentedSimplexToFin.{u}.op)) =
    nerveMap (AsSmall.down ⋙ augmentedSimplexToFin.{u}) ≫
      nerveReverse FintypeCat.Skeleton.{u} := by
  ext m σ
  rfl

/-- The augmented simplicial object of a functor, read backwards after a map. -/
theorem augmentedReverse_augmentedSimplicialPower {S D : SSet.{u}}
    (F : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ S) (s : S ⟶ D.op) :
    augmentedReverse ≫ opFunctor.map (augmentedSimplicialPower F ≫ s) ≫
        opFunctorCompOpFunctorIso.hom.app D =
      nerveMap (AsSmall.down ⋙ augmentedSimplexToFin.{u}) ≫
        (nerveReverse _ ≫ opFunctor.map F) ≫
          opFunctor.map s ≫ opFunctorCompOpFunctorIso.hom.app D := by
  rw [augmentedSimplicialPower, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc augmentedReverse, augmentedReverse_nerveMap, Category.assoc, Category.assoc]

end InfinityCat
