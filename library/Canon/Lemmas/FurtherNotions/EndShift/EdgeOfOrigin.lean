/-
The edge of the half-plane after the origin.
-/
import Canon.Lemmas.Published5.EndShift.HalfPlane

/-!
# The edge of the half-plane after the origin

End charts reverse the orientation, so that their second coordinate increases along the boundary in
its direction.  For the half-plane with the marked point `(0, 0)` the reflection is such a chart,
and the identity is not.  The edge after the marked point is the half-line of the points `(0, y)`
with `y < 0`, to which a forward motion carries the marked point.

## Main results

* `FurtherNotions.EndShift.isEndCharts_flipChart`, `FurtherNotions.EndShift.not_isEndCharts_refl`.
* `FurtherNotions.EndShift.edgeAfter_flipChart`: the edge after the origin.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.HalfPlaneBoundary Skein.RelFibred MixedLemmas.Skein Published5.EndShift

namespace FurtherNotions.EndShift

/-- The inverse of the reflection on the boundary line. -/
theorem flipChart_symm_halfPoint (y : ℝ) :
    SurfaceDiagram.flipChart.symm (halfPoint 0 y) = halfPoint 0 (-y) := by
  have h := SurfaceDiagram.flipChart.left_inv
    (SurfaceDiagram.mem_flipChart_source (halfPoint 0 (-y)))
  rwa [flipChart_halfPoint, neg_neg] at h

/-- The reflection is an end chart of the half-plane with the marked point `(0, 0)`. -/
theorem isEndCharts_flipChart : IsEndCharts halfPlaneOrientation {halfPoint 0 0}
    fun _ : Fin 1 => SurfaceDiagram.flipChart where
  isSmoothChart _ := SurfaceDiagram.isSmoothChart_flipChart
  target_eq _ := eq_univ_of_forall SurfaceDiagram.mem_flipChart_target
  disjoint i j h := absurd (Subsingleton.elim i j) h
  range_eq := by rw [range_const, flipChart_symm_halfPoint, neg_zero]
  source_subset _ := ⟨halfPoint 0 0, fun _ _ => mem_univ _⟩
  preservesAt _ x _ := preservesAt_neg_flipChart x

/-- The identity is not an end chart of the half-plane. -/
theorem not_isEndCharts_refl (B : Set (EuclideanHalfSpace 2)) : ¬ IsEndCharts halfPlaneOrientation B
    fun _ : Fin 1 => OpenPartialHomeomorph.refl (EuclideanHalfSpace 2) := fun h =>
  (halfPlaneOrientation.preservesAt_id (halfPoint 0 0)).not_neg (h.preservesAt 0 _ (mem_univ _))

/-- **The edge after the origin** goes down the boundary line. -/
theorem edgeAfter_flipChart {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)}
    (hU : (U : Set (EuclideanHalfSpace 2)) = {halfPoint 0 0}ᶜ) :
    edgeAfter U (fun _ : Fin 1 => SurfaceDiagram.flipChart) 0 = {x | x.1 0 = 0 ∧ x.1 1 < 0} := by
  have hb : ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 ↔
      x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun x =>
    (Manifold.mem_boundary_euclideanHalfSpace_iff x).symm
  have hm : ∀ y : ℝ, y ≠ 0 → bpt y ∈ (U : Set (EuclideanHalfSpace 2)) ∩
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun y hy => by
    refine ⟨?_, (hb _).1 (bpt_val_zero y)⟩
    rw [hU, mem_compl_singleton_iff, ← bpt_eq_halfPoint]
    exact fun h => hy (by simpa [bpt_val_one] using congrArg (fun x => x.1 1) h)
  rw [edgeAfter, flipChart_symm_halfPoint, ← bpt_eq_halfPoint]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨hxU, hxb⟩ := connectedComponentIn_subset _ _ hx
    refine ⟨(hb x).2 hxb, not_le.1 fun h => ?_⟩
    have hc : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 := by fun_prop
    obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn (hm (-1) (by norm_num))) hx hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simp [bpt_val_one], h⟩)
    obtain ⟨hzU, hzb⟩ := connectedComponentIn_subset _ _ hz
    refine (hU ▸ hzU : z ∈ ({halfPoint 0 0}ᶜ : Set _)) ?_
    rw [mem_singleton_iff, eq_bpt ((hb z).2 hzb), bpt_eq_halfPoint]
    exact congrArg _ hz0
  · rw [eq_bpt hx.1]
    refine (isPreconnected_Iio.image bpt continuous_bpt.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (show (-1 : ℝ) ∈ Iio 0 by norm_num)) ?_ (mem_image_of_mem _ hx.2)
    rintro _ ⟨y, hy, rfl⟩
    exact hm y (ne_of_lt hy)

end FurtherNotions.EndShift
