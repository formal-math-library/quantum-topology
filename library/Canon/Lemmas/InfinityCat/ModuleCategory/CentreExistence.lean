import Canon.Lemmas.InfinityCat.ModuleCategory.OfModule

/-!
# Left modules as left-tensored infinity-categories

A left module in a symmetric monoidal infinity-category with a lax symmetric monoidal functor to
presentable infinity-categories is a left-tensored infinity-category.

## Main results

* `InfinityCat.exists_isModuleCategory`
-/

universe w u

open CategoryTheory SSet Limits

namespace InfinityCat

/-- **Every left module is a left-tensored infinity-category.** -/
theorem exists_isModuleCategory {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [hq : IsSymmetricMonoidal q] {U : V ⟶ PrLTensor.{w, u}}
    (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
    (N : {N : NDelta.{u + 1} 1 ⟶
        (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1}) //
      haveI := isDeltaMonoidal_of_isPullback_cut
        (IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)) ‹_›
      IsLeftModuleObject (pullback.snd q (NDelta.cut.{u + 1} 1)) (N ≫ selfTensored.toOperad _) N}) :
    ∃ (T M : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T),
      IsModuleCategory (moduleDiagram q U N.1) p r :=
  have := isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback q (NDelta.cut.{u + 1} 1)) hq
  ⟨_, _, _, _, isModuleCategory_target hq.isCoCartesianFibration hU N.2⟩

end InfinityCat
