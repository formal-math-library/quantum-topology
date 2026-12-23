import Canon.Lemmas.FurtherTheory.ModuleAlong.Cocontinuous
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitLaw

/-!
# The unit law for a monoidal functor

A monoidal functor `f : A ⟶ B` that preserves small colimits makes `B` a right module category over
`A`, and `B ⊗_A A = B`.

## Main results

* `FurtherTheory.exists_isRelativeTensor_rightModuleOfFunctor`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat

namespace FurtherTheory

variable {A B : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {q : B ⟶ NDelta.{w + 1} 1} {f : A ⟶ B}

/-- **The unit law for a monoidal functor** `f : A ⟶ B` that preserves small colimits: `B` is the
tensor product of `B` and `A` over `A`. -/
theorem exists_isRelativeTensor_rightModuleOfFunctor (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hpc : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T)
    (hB : HasSmallColimits.{w} (deltaUnderlying 1 q : SSet.{w + 1}))
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1))) :
    ∃ P, IsRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra q f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) (T := deltaUnderlying 1 q) P := by
  have key : ∀ S : ((ihom (Δ[1] : SSet.{w + 1})).obj B).Subcomplex,
      S = selfTensored (reversedMonoidal q) →
        ∃ P, IsRelativeTensor.{w} p (pullback.fst f (S.ι ≫ arrowEnd B 1))
          (leftModuleOfFunctor.toAlgebra p (𝟙 A)) (T := deltaUnderlying 1 q) P := by
    rintro _ rfl
    obtain ⟨P, -, hP, -⟩ := exists_isRelativeTensor_unit
      (ModuleAlong.isCocontinuouslyTensored_right hp hq hf hA hpc hB hqc hfc)
    obtain ⟨R, -, hR⟩ := UnitBar.exists_isEquivalence_rightSource hp hq hf.1
    exact ⟨P ≫ R, hP.comp_isEquivalence hR⟩
  exact key _ (ModuleReversal.rightSelfTensored_eq_selfTensored q)

end FurtherTheory
