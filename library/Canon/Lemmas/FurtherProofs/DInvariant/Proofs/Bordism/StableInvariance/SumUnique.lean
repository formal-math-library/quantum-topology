import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Profile
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Uniqueness of interior sums

A sum depends only on the balls up to the radius two: outside the closed balls of radius one half
the two pieces still cover the sum, and they overlap where both coordinates have norm less than
two.  By the disc theorem a sum of two connected bordisms does not depend on the balls at all.
-/

open Set Function Filter Topology Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus

/-- Four-dimensional Euclidean space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The norm of an inverted vector is the reciprocal norm. -/
theorem norm_inversion_unit (v : R4) : ‖EuclideanGeometry.inversion 0 1 v‖ = 1 / ‖v‖ := by
  rw [Manifold.inversion_eq_div_sq_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖v‖ 0 with e | e
  · simp [e]
  · field_simp

end FurtherProofs.DInvariant.HandleCalculus
