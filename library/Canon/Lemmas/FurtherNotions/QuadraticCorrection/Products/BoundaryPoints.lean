/-
Boundary points of a 2-handlebody.
-/
import Canon.Lemmas.Manifold.BoundaryPiece
import Canon.Lemmas.FurtherNotions.SpinSurface.HandleParts

/-!
# Boundary points of a 2-handlebody

The points `D² × S¹` of the handles and the points of the 3-sphere off the open solid tori of the
tube lie in the boundary of the 2-handlebody.

## Main results

* `FurtherNotions.QuadraticCorrection.handle_mem_boundary`.
* `FurtherNotions.QuadraticCorrection.ball_mem_boundary`.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- The part `D² × S¹` of a handle lies in the boundary. -/
theorem handle_mem_boundary (h : Lasagna.IsHandleMaps oW T b η) (i : Fin m) {q : ℂ × ℂ}
    (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ = 1) : η i q ∈ (𝓡∂ 4).boundary W := by
  have := h.t2Space
  have key : MapsTo (η i) (ball 0 1 ×ˢ sphere 0 1) ((𝓡∂ 4).boundary W) := fun q hq => by
    have hq1 := mem_ball_zero_iff.1 hq.1
    have hqb : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨ball_subset_closedBall hq.1, sphere_subset_closedBall hq.2⟩
    refine Manifold.isBoundaryPoint_of_notMem_interior (by simp)
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
      (h.continuousOn_handle i) (h.injOn_handle i) hqb ?_ fun hint => ?_
    · have hs : IsOpen {q : ℂ × ℂ | ‖q.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      exact Filter.mem_of_superset ((SpinSurface.isOpen_image_handle h i hs fun _ hq => hq).mem_nhds
        ⟨q, ⟨hqb, hq1⟩, rfl⟩) (image_mono inter_subset_left)
    · rw [interior_prod_eq, interior_closedBall _ one_ne_zero] at hint
      exact (mem_ball_zero_iff.1 hint.2).ne (mem_sphere_zero_iff_norm.1 hq.2)
  have hcl : closure (ball (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1) = closedBall 0 1 ×ˢ sphere 0 1 := by
    rw [closure_prod_eq, closure_ball _ one_ne_zero, isClosed_sphere.closure_eq]
  have := key.closure_of_continuousOn (hcl ▸ (h.continuousOn_handle i).mono
    (prod_mono Subset.rfl sphere_subset_closedBall))
  rw [hcl, ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)).closure_eq] at this
  exact this ⟨mem_closedBall_zero_iff.2 h1, mem_sphere_zero_iff_norm.2 h2⟩

/-- The exterior of the tube lies in the boundary. -/
theorem ball_mem_boundary (h : Lasagna.IsHandleMaps oW T b η)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ T.exterior) :
    b y ∈ (𝓡∂ 4).boundary W := by
  have := h.t2Space
  have hy1 := mem_sphere_zero_iff_norm.1 y.2
  by_cases hn : b y ∈ ⋃ j, η j '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
  · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hn
    obtain ⟨h1, h2⟩ := (h.ball_eq_handle_iff hy1.le hq).1 e.symm
    rw [← e]
    refine handle_mem_boundary h j h1.le (le_antisymm (mem_closedBall_zero_iff.1 hq.2) ?_)
    rwa [Subtype.ext h2, T.apply_mem_exterior_iff] at hy
  have hK : IsClosed (⋃ j, η j '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :=
    isClosed_iUnion_of_finite fun j => by
      simpa using SpinSurface.isClosed_image_handle h j isClosed_univ
  refine Manifold.isBoundaryPoint_of_notMem_interior rfl (isCompact_closedBall 0 1)
    h.continuousOn_ball h.injOn_ball (sphere_subset_closedBall y.2) ?_ fun hint => ?_
  · exact Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hn) fun x hx =>
      (SpinSurface.ball_or_handle_of_isHandleMaps h x).resolve_right fun ⟨j, q, hq, e⟩ =>
        hx (mem_iUnion.2 ⟨j, q, hq, e⟩)
  · rw [interior_closedBall _ one_ne_zero] at hint
    exact (mem_ball_zero_iff.1 hint).ne hy1

end FurtherNotions.QuadraticCorrection

end
