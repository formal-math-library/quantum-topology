import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Vectors tangent to the boundary of a half-space

A line through a boundary point of a manifold modelled on a half-space stays in the model near the
point exactly if the first coordinate of its direction is zero; through an interior point every line
does.
-/

open Set
open scoped Manifold Topology

namespace ModelWithCorners

/-- In a model half-space the lines that stay in the half-space near a point are all lines through
the interior points and, for a boundary point, those parallel to the boundary. -/
theorem eventually_add_smul_mem_range_iff {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (x : M) (u : EuclideanSpace ℝ (Fin n)) :
    (∀ᶠ t : ℝ in 𝓝 0, extChartAt (𝓡∂ n) x x + t • u ∈ range (𝓡∂ n)) ↔
      ((𝓡∂ n).IsBoundaryPoint x → u 0 = 0) := by
  have hx : 0 ≤ extChartAt (𝓡∂ n) x x 0 := by
    have h : extChartAt (𝓡∂ n) x x ∈ range (𝓡∂ n) := by simp [extChartAt]
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  rw [isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace,
    range_modelWithCornersEuclideanHalfSpace]
  change (∀ᶠ t : ℝ in 𝓝 0, 0 ≤ extChartAt (𝓡∂ n) x x 0 + t * u 0) ↔
    (0 = extChartAt (𝓡∂ n) x x 0 → u 0 = 0)
  generalize extChartAt (𝓡∂ n) x x 0 = y at hx
  obtain rfl | hy := hx.eq_or_lt
  · refine ⟨fun h _ => ?_, fun h => by simp [h rfl]⟩
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    have h₁ := h (y := ε / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos (by linarith)]; linarith)
    have h₂ := h (y := -(ε / 2)) (by
      rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · refine ⟨fun _ h => absurd h hy.ne, fun _ => ?_⟩
    have h : Filter.Tendsto (fun t : ℝ => y + t * u 0) (𝓝 0) (𝓝 (y + 0 * u 0)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at h
    exact (h.eventually (lt_mem_nhds hy)).mono fun t ht => ht.le

end ModelWithCorners
