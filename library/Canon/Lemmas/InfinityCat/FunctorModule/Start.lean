import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule

/-!
# The objects of the module of a symmetric monoidal functor

Let `f : V ⟶ B` be a symmetric monoidal functor, which makes `B` a module over `V`.  The family of
objects of `B` that an object of this module is, is the start of the edge of tuples by which the
object is given.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.functorModuleFamily_ι`, and `FurtherNotions.functorModuleFamily_app` on simplices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (f : V ⟶ B)

/-- The family of an object of the module is the start of its edge of tuples. -/
theorem functorModuleFamily_ι (n : ℕ) :
    functorModuleFamily qB f n ≫ (fibre qB (NFin.pt (n + 1))).ι =
      (fibre (functorModule.toBase qB f) (NMarked.pt n)).ι ≫
        (pullback.fst _ _ ≫ selfModule.arrow qB) ≫ arrowEnd B 0 := by
  refine (Category.assoc _ _ _).trans ((congrArg (fibreMap (pullback.fst _ _) rfl _ ≫ ·)
    (TransformationArrows.fibreStart_ι (p := qB) (α := MarkedFin.forgetMarked) _ _
      (ComposableArrows.ext₀ rfl))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.arrow qB ≫ arrowEnd B 0)
    (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))

/-- The family of an object of the module is the start of its edge of tuples, on simplices. -/
theorem functorModuleFamily_app {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (s : (fibre (functorModule.toBase qB f) (NMarked.pt n) : SSet.{u}).obj m) :
    ((functorModuleFamily qB f n).app m s).1 =
      (arrowEnd B 0).app m ((pullback.fst _ _ ≫ selfModule.arrow qB :
          functorModule qB f ⟶ _).app m s.1) := by
  have h := ConcreteCategory.congr_hom (congr_app (functorModuleFamily_ι qB f n) m) s
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
  exact h

end FurtherNotions
