import Canon.Lemmas.FloerAnalysis.IND.RegionMorse

/-!
# Non-degenerate critical points on a Riemann surface

The proofs ask of a function on a Riemann surface at a point that its second derivative in the chart
is non-degenerate, `FloerAnalysis.RegionIndex.HasRegularHessian`. This is the condition on the
Hessian in `Manifold.IsNondegenerateCriticalPointB`, for the surface as a real manifold modelled on
the complex plane. So a critical point has it exactly when it is non-degenerate.
-/

open scoped Manifold

namespace Published2.Links.RiemannSurface

open FloerAnalysis.RegionIndex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The second derivative** of the proofs is the official Hessian in the chart. -/
theorem hasRegularHessian_iff (f : S → ℝ) (p : S) :
    HasRegularHessian f p ↔
      ∀ u : ℂ, u ≠ 0 → ∃ v : ℂ, Manifold.chartHessianB 𝓘(ℝ, ℂ) f p u v ≠ 0 := by
  simp [HasRegularHessian, Manifold.chartHessianB]

/-- **Non-degenerate critical points.** A point of a Riemann surface is a non-degenerate critical
point of a function exactly when it is a critical point whose second derivative in the chart is
non-degenerate in the sense of the proofs. -/
theorem isNondegenerateCriticalPointB_iff [RiemannSurface S] (f : S → ℝ) (p : S) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ) f p ↔
      Manifold.IsCriticalPoint 𝓘(ℝ, ℂ) f p ∧ HasRegularHessian f p := by
  rw [hasRegularHessian_iff]
  exact and_iff_right BoundarylessManifold.isInteriorPoint

end Published2.Links.RiemannSurface
