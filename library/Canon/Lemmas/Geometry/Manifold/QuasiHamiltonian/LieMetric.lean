import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.MaurerCartanChart
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Graphical

/-!
# The form of an orthogonal structure is a Lie metric

A nondegenerate symmetric form on the Lie algebra of a Lie group that the adjoint representation
preserves is invariant under the bracket as well.

## Main results

* `LieGroup.OrthogonalStructure.isLieMetric`: the form is a Lie metric.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [LieGroup I (minSmoothness ℝ 3) G]

/-- The form of an orthogonal structure on `G` is a Lie metric on the Lie algebra of `G`. -/
theorem OrthogonalStructure.isLieMetric [CompleteSpace E] (m : OrthogonalStructure I G) :
    m.form.IsLieMetric where
  isSymm := m.isSymm
  nondegenerate := m.nondegenerate
  lieInvariant d a b := by
    let B : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (m.form : E →ₗ[ℝ] E →ₗ[ℝ] ℝ))
    have h := structureForm_invariant I (G := G) B (fun g x y => by
      rw [chartAd_eq_adjointRep]
      exact m.adjoint_invariant g x y) d a b
    have e : ∀ p q x y : E, B p y + B x q = 0 → B (-p) y = -B x (-q) := fun p q x y hp => by
      rw [map_neg, map_neg, neg_neg]
      exact neg_eq_of_add_eq_zero_right hp
    rw [bracket_eq_neg_structureForm, bracket_eq_neg_structureForm]
    exact e _ _ _ _ h

end LieGroup
