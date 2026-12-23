import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Manifold.Orientation
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Existence of dual tubes

The manifold reglued along the twist of a tube, with the tube of its new core and the identity
as identification, is a dual tube.
-/

open Set Filter Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

/-- The standard orientation of the coordinates of a tube. -/
@[reducible] def tubeModelOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

end FurtherProofs.DInvariant.FloerAnalysis

end
