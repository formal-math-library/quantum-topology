import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# Cocontinuous module categories of monoidal functors

Let `p` and `q` be monoidal infinity-categories with small colimits that their tensor products
preserve in each variable, and let a monoidal functor between them preserve small colimits.  Then
`q` is cocontinuously tensored over `p` through the functor, from the left and from the right.

## Main results

* `FurtherTheory.ModuleAlong.isCocontinuouslyTensored`
* `FurtherTheory.ModuleAlong.isCocontinuouslyTensored_right`
-/

universe w

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat

namespace FurtherTheory.ModuleAlong

variable {A B : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {q : B ⟶ NDelta.{w + 1} 1} {f : A ⟶ B}

/-- **A cocontinuous monoidal functor makes its target cocontinuously tensored from the left.** -/
theorem isCocontinuouslyTensored (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hpc : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T)
    (hB : HasSmallColimits.{w} (deltaUnderlying 1 q : SSet.{w + 1}))
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1))) :
    IsCocontinuouslyTensored.{w} p (leftModuleOfFunctor.toAlgebra q f) := by
  obtain ⟨-, S, -, hS, -⟩ := exists_action hp hq hf
  obtain ⟨hT, hD, R, h, h'⟩ := id hS
  exact
    { tensored := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hq hf
      hasSmallColimits_acting := hA
      hasSmallColimits := hasSmallColimits_of_isEquivalence ⟨hD, hT, S, h'.symm, h.symm⟩ hB
      product := hpc
      action := fun _ => preservesColimitsInEachVariable_action hp hq hf hfc hqc }

/-- **A cocontinuous monoidal functor makes its target cocontinuously tensored from the right.** -/
theorem isCocontinuouslyTensored_right (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hpc : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T)
    (hB : HasSmallColimits.{w} (deltaUnderlying 1 q : SSet.{w + 1}))
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1))) :
    IsCocontinuouslyTensored.{w} (reversedMonoidal p)
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal q) f) := by
  obtain ⟨-, S, -, hS, -⟩ := exists_right_action hp hq hf
  obtain ⟨hT, hD, R, h, h'⟩ := id hS
  obtain ⟨hA', hpc'⟩ := RightTensored.hasSmallColimits_reversedMonoidal hp hA hpc
  exact
    { tensored := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
        hq.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hf)
      hasSmallColimits_acting := hA'
      hasSmallColimits := hasSmallColimits_of_isEquivalence ⟨hD, hT, S, h'.symm, h.symm⟩ hB
      product := hpc'
      action := fun _ => preservesColimitsInEachVariable_right_action hp hq hf hfc hqc }

end FurtherTheory.ModuleAlong
