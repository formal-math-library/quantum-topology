import Canon.Lemmas.FurtherTheory.LeftTensored.SelfTensored
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction

/-!
# The target of a monoidal functor as tensored from the right

Through a monoidal functor `f : A ⟶ B` the infinity-category `B` is tensored over `A` from the
right, because the action from the right is the action of the reverse from the left.

## Main results

* `FurtherTheory.FunctorBar.isLeftTensored_rightModuleOfFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.FunctorBar

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The pullback along a monoidal functor of a subcomplex of edges that equals the action from the
left is left tensored. -/
theorem isLeftTensored_of_eq {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex}
    (hS : S = selfTensored qB) (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hf : IsMonoidalFunctor p qB f) : IsLeftTensored p (pullback.fst f (S.ι ≫ arrowEnd B 1)) := by
  subst hS
  exact LeftTensored.isLeftTensored_leftModuleOfFunctor hp hqB hf

/-- **`B`, as tensored over `A` from the right through a monoidal functor, is right tensored.** -/
theorem isLeftTensored_rightModuleOfFunctor (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hf : IsMonoidalFunctor p qB f) :
    IsLeftTensored (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra qB f) :=
  isLeftTensored_of_eq (ModuleReversal.rightSelfTensored_eq_selfTensored qB) hp.reversedMonoidal
    hqB.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hf)

end FurtherTheory.FunctorBar
