import Canon.InfinityCat.AssociativeFunctor

/-!
# Functors of underlying monoidal infinity-categories

The passage from symmetric monoidal functors to monoidal functors of the underlying monoidal
infinity-categories respects composition and identities.

## Main results

* `FurtherTheory.associativeFunctor_comp`, `FurtherTheory.associativeFunctor_id`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FurtherTheory

variable {A B C : SSet.{u}} {qA : A ⟶ NFin} {qB : B ⟶ NFin} {qC : C ⟶ NFin}

/-- The functor of underlying monoidal infinity-categories of a composite. -/
theorem associativeFunctor_comp {F : A ⟶ B} {G : B ⟶ C} (hF : F ≫ qB = qA) (hG : G ≫ qC = qB) :
    associativeFunctor F hF ≫ associativeFunctor G hG =
      associativeFunctor (F ≫ G) ((Category.assoc _ _ _).trans ((congrArg _ hG).trans hF)) := by
  refine Limits.pullback.hom_ext ?_ ?_
  · simp only [associativeFunctor, Category.assoc, Limits.pullback.lift_fst,
      Limits.pullback.lift_fst_assoc]
  · simp only [associativeFunctor, Category.assoc, Limits.pullback.lift_snd]

/-- The functor of underlying monoidal infinity-categories of an identity. -/
theorem associativeFunctor_id (h : 𝟙 A ≫ qA = qA) : associativeFunctor (𝟙 A) h = 𝟙 _ := by
  refine Limits.pullback.hom_ext ?_ ?_
  · rw [associativeFunctor, Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
  · rw [associativeFunctor, Limits.pullback.lift_snd, Category.id_comp]

end FurtherTheory
