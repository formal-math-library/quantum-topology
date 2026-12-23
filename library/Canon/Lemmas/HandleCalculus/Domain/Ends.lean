/-
Ends of bordisms realised as domains of manifolds without boundary.
-/
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Bordism.StableInvariance.Puncture

/-!
# Ends of domains

## Main results

* `BordismB.HandleCalculus.range_notMem_nhds_inEnd`: the incoming end of a domain of a manifold
  without boundary goes to no interior point of the domain.
* `BordismB.HandleCalculus.range_ne_ball_prod_univ`: the open ball times the circle is no domain.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace BordismB

namespace HandleCalculus

/-- In a manifold without boundary the image of a domain is a neighbourhood of no point of its
incoming end. -/
theorem range_notMem_nhds_inEnd {m : ℕ} {M N : ClosedOrientedManifold m} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [BoundarylessManifold I X]
    {o : Manifold.Orientation I X} {W : BordismB M N} {ι : W.carrier → X}
    (h : IsDomain o W ι) (x : M.carrier) : range ι ∉ 𝓝 (ι (W.inEnd x)) := fun hx =>
  absurd (((h.isLocalDiffeomorphAt hx).isBoundaryPoint_iff (by simp)).1 (inEnd_mem_boundary W x))
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      BoundarylessManifold.isInteriorPoint)

/-- A continuous image of a bordism is not the open ball times the circle. -/
theorem range_ne_ball_prod_univ {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hι : Continuous ι) :
    range ι ≠ Metric.ball 0 1 ×ˢ univ := fun h => by
  have h1 : IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have h2 := (isCompact_range hι).image continuous_fst
    rw [h, fst_image_prod _ univ_nonempty] at h2
    exact h2.isClosed
  have h3 := h1.closure_eq
  rw [closure_ball _ one_ne_zero] at h3
  have : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Metric.closedBall 0 1 := by simp
  rw [h3] at this
  simp at this

end HandleCalculus

end BordismB
