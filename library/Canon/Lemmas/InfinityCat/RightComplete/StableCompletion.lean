import Canon.Lemmas.InfinityCat.DiagramCoreflection.StablePart
import Canon.Lemmas.InfinityCat.RightComplete.TowerFibres
import Canon.Lemmas.InfinityCat.RightComplete.TowerShift

/-!
# The right completion is stable

The right completion of a stable infinity-category with a t-structure is stable.

See more: Lurie, *Higher algebra*, Proposition 1.2.1.17.

## Main results

* `InfinityCat.isStableCategory_rightCompletion`: stability.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- Some tower of zero objects is a truncation tower. -/
theorem exists_isZeroVertex_truncationTowers :
    ∃ v ∈ truncationTowers P Q, IsZeroVertex ((ihom (nerve (ULift.{u} ℤ))).obj C) v := by
  have := h.isStableCategory.quasicategory
  obtain ⟨c, hc⟩ := h.isStableCategory.exists_zero
  choose R hR using exists_isCoreflector_connectiveFrom h
  let v := diagramVertex (SSet.const c : nerve (ULift.{u} ℤ) ⟶ C)
  have hv : ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ v) := fun k => by
    rwa [show (SSet.evalAt C k).app _ v = c from
      (evalAt_app_diagramVertex _ k).trans (SSet.const_app_vertex c k)]
  refine ⟨v, (mem_truncationTowers_iff_isInvertibleEdge hR h).2
    ⟨fun k => (FurtherTheory.isTStructure_degree h _).zero_mem (hv k), fun {k l} e => ?_⟩,
    isZeroVertex_of_evalAt hv⟩
  have hv' := fun k => evalAt_app_eq_homOfVertex_app v k ▸ hv k
  exact (IsStronglyInitial.isInvertibleEdge (isStronglyInitial_of_isHomInitial (hv' k).1)
    (isStronglyInitial_of_isHomInitial (hv' l).1) _).map _

/-- **The right completion of a t-structure is stable.** -/
theorem isStableCategory_rightCompletion :
    IsStableCategory (rightCompletion C P Q : SSet.{u}) := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  choose R hR using exists_isCoreflector_connectiveFrom h
  obtain ⟨T, hT⟩ := exists_isCoreflector_connectiveTowers h
  exact hT.isStableCategory (truncationTowers_subset h)
    (fun _ _ _ hg hb => mem_truncationTowers_of_isInvertibleEdge hR h hg hb)
    (isStableCategory_ihom _ hC) (exists_isZeroVertex_truncationTowers h)
    (app_mem_truncationTowers_of_isPullbackSquare h hT) (reindexTransformation C lowerTo)
    (ι₁_reindexTransformation_id _) isEquivalence_ι₀_lowerTo
    (fun _ _ hxy => hxy.mem_truncationTowers_iff h)
    fun _ _ hxy hy => hxy.isCoreflectionArrow_lowerTo h hy

end InfinityCat
