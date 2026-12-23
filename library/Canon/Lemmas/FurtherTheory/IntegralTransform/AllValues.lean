/-
A functor has a right adjoint exactly when it has a value at every object.
-/
import Canon.Lemmas.FurtherTheory.IntegralTransform.AdjointValues
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects

/-!
# Right adjoints and their values

The values of a right adjoint are defined for each object by itself.  The functor has a right
adjoint if and only if there is a value at every object, as in Proposition 6.1.11 of Cisinski's
book.

## Main results

* `InfinityCat.exists_adjunction_iff_isRightAdjointValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open FurtherTheory.IntegralTransform

namespace InfinityCat

variable {C E : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}

/-- The counit edge of an object over `y` ends at `y`. -/
theorem δ_zero_counitEdge {y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌}
    (v : (overObjects (fibreMap hC h (NDelta.corolla 1)) y) _⦋0⦌) :
    E.δ 0 (SSet.yonedaEquiv (counitEdge v ≫ (deltaUnderlying 1 qE).ι)) = y.1 := by
  rw [counitEdge, Category.assoc, δ_zero_component, reassoc_of% overObjects.ι₁_homotopy]
  simp only [NatTrans.comp_app_apply, InfinityCat.const_app_vertex]
  rfl

/-- **A functor has a right adjoint if and only if it has a value at every object.** -/
theorem exists_adjunction_iff_isRightAdjointValue [InnerFibration qE] [InnerFibration qC] :
    (∃ G : (⟨(deltaUnderlying 1 qE : SSet.{u}), quasicategory_fibre _ _⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre qC (NDelta.corolla 1) : SSet.{u}), quasicategory_fibre _ _⟩,
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1))) G)) ↔
      ∀ y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌,
        ∃ (c : C _⦋0⦌) (e : E _⦋1⦌), E.δ 0 e = y.1 ∧ IsRightAdjointValue hC h c e := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hq (y) := quasicategory_overObjects (fibreMap hC h (NDelta.corolla 1)) y
  refine ⟨fun ⟨G, ⟨adj⟩⟩ y => ?_, fun H => exists_adjunction_of_overObjects _ fun y => ?_⟩
  · exact ⟨_, _, δ_zero_counitEdge (adj.counitObject y), (isRightAdjointValue_iff _ _).2 ⟨y, _,
      (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject y), rfl, rfl⟩⟩
  · obtain ⟨c, e, he, hv⟩ := H y
    obtain ⟨y', v, hv', -, rfl⟩ := (isRightAdjointValue_iff _ _).1 hv
    obtain rfl : y' = y := Subtype.ext ((δ_zero_counitEdge v).symm.trans he)
    exact ⟨v, (isStronglyFinal_iff_isHomTerminal v).2 hv'⟩

end InfinityCat
