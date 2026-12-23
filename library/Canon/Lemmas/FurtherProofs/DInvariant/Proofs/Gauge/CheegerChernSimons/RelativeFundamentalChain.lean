import Canon.Lemmas.Geometry.Manifold.ChainIntegral

/-!
# Smooth relative fundamental chains

For an open set `U` containing the boundary of a compact oriented three-manifold there is a
smooth singular chain in the interior with boundary in `U` that represents the orientation at
every point off `U`, and the integral of a three-form that vanishes on `U` is its integral over
this chain.  Near each point the chain differs from a signed affine simplex of a chart by a
smooth boundary and a chain away from the point, and three-forms integrate to zero over
boundaries.
-/

open Module AlgebraicTopology Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

/-- A form that vanishes at all points of the simplices of a chain has integral zero over it. -/
theorem chainIntegral_eq_zero_of_forall_eq_zero {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {c : SmoothSimplex I M k →₀ ℤ}
    (h : ∀ σ ∈ c.support, ∀ t, η (σ.1 t) = 0) : chainIntegral I η c = 0 := by
  rw [chainIntegral, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => smul_eq_zero_of_right _ ?_
  refine (MeasureTheory.setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet
    fun x hx => ?_).trans (MeasureTheory.integral_zero _ _)
  rw [SmoothSimplex.affine_of_mem σ hx, h σ hσ]
  rfl

end FurtherProofs.DInvariant.Manifold
