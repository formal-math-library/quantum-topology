import Canon.Lemmas.FurtherTheory.FunctorBar.Levels
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits

/-!
# Presentable right modules of monoidal functors

Let `f : A ⟶ B` be a monoidal functor that preserves small colimits.  If `B` is presentable and its
tensor product preserves small colimits in each variable, then `B` is presentably tensored over `A`
from the right.

## Main results

* `FurtherTheory.isPresentablyLeftTensored_rightModuleOfFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The pullback along `f` of a subcomplex of edges that is the action of the reverse of `B` from
the left is presentably tensored over `A`. -/
theorem isPresentablyLeftTensored_of_eq {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex}
    (hS : S = selfTensored (reversedMonoidal q)) (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    (hB : ∃ _ : Quasicategory (deltaUnderlying 1 q : SSet.{u}),
      InfinityCat.IsPresentable.{w} (deltaUnderlying 1 q : SSet.{u}))
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T) :
    IsPresentablyLeftTensored.{w} (reversedMonoidal p) (pullback.fst f (S.ι ≫ arrowEnd B 1)) := by
  subst hS
  obtain ⟨-, R, -, hR, -⟩ := ModuleAlong.exists_right_action hp hq hf
  obtain ⟨hQ, _, -⟩ := id hR
  exact ⟨FunctorBar.isLeftTensored_of_eq rfl hp.reversedMonoidal hq.reversedMonoidal
      (ModuleReversal.isMonoidalFunctor_reversed hf),
    ⟨hQ, hR.isPresentable_iff.2 hB.choose_spec⟩,
    fun T hT => ModuleAlong.preservesColimitsInEachVariable_right_action hp hq hf hfc hqc hT⟩

/-- **`B` is presentably tensored over `A` from the right** through a monoidal functor that
preserves small colimits. -/
theorem isPresentablyLeftTensored_rightModuleOfFunctor (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    (hB : ∃ _ : Quasicategory (deltaUnderlying 1 q : SSet.{u}),
      InfinityCat.IsPresentable.{w} (deltaUnderlying 1 q : SSet.{u}))
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T) :
    IsPresentablyLeftTensored.{w} (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) :=
  isPresentablyLeftTensored_of_eq (ModuleReversal.rightSelfTensored_eq_selfTensored q) hp hq hf hB
    hfc hqc

end FurtherTheory
