import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Finish
import Canon.Lemmas.FurtherNotions.SelfModule.Segal

/-!
# A symmetric monoidal infinity-category is a module over itself

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.isCommutativeModule_selfModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **A symmetric monoidal infinity-category is a module over itself.** -/
theorem isCommutativeModule_selfModule (hq : IsSymmetricMonoidal q) :
    IsCommutativeModule q (selfModule.toBase q) (selfModule.toAlgebra q) := by
  have hc := hq.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have e : NMarked.forgetMarkedArrow.{u} ≫ arrowEnd NFin.{u} 1 = NMarked.collapse :=
    transformationArrow_arrowEnd_one MarkedFin.forgetMarked
  refine ⟨hq, selfModule.toAlgebra_comp q, ?_,
    TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hc,
    fun e he => selfModule.isCoCartesianEdge_toAlgebra hc he, selfModule_segal hq⟩
  exact coCartesianArrowsOver.isIsofibration_of_isPullback (g := NMarked.forgetMarkedArrow) hc
    (e.symm ▸ IsPullback.of_hasPullback q NMarked.collapse) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

end FurtherNotions
