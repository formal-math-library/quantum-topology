import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap

/-!
# The map of tensored infinity-categories that a monoidal functor induces

A monoidal functor `w : B ⟶ B'` under `A` induces exactly one map from `B` to `B'`, both tensored
over `A`.

## Main results

* `InfinityCat.IsMonoidalFunctor.existsUnique_isInducedModuleMap`: there is exactly one such map.
-/

universe u

open CategoryTheory SSet Limits

namespace InfinityCat

variable {A B B' : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {q' : B' ⟶ NDelta.{u} 1} {g : A ⟶ B}
  {g' : A ⟶ B'} {w : B ⟶ B'}

/-- **A monoidal functor under `A` induces exactly one map** of infinity-categories tensored over
`A`. -/
theorem IsMonoidalFunctor.existsUnique_isInducedModuleMap (hw : IsMonoidalFunctor q q' w)
    (hgw : g ≫ w = g') : ∃! S, IsInducedModuleMap q q' g g' w S := by
  subst hgw
  obtain ⟨S, hS, hSw⟩ := hw.exists_moduleMap g
  refine ⟨S, ⟨hS, hSw⟩, fun R hR => pullback.hom_ext (hR.1.trans hS.symm) ?_⟩
  refine (cancel_mono (Subcomplex.ι (selfTensored q'))).1 ?_
  simpa only [leftModuleOfFunctor.arrow, Category.assoc] using hR.2.trans hSw.symm

end InfinityCat
