import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Surgery on the unit circle of the `(z₂, z₃)`-plane

The coordinates `X = (|z|² - 1, 2 z₀, 2 z₁)`, `Y = (2 z₂, 2 z₃)` are those of the stereographic
projection of the four-sphere, up to a positive factor.  Outside the circle `X = 0` the pair of
directions `(X / |X|, Y / |X|)` identifies `ℝ⁴` with `S² × S²` without a sphere and a point.
-/

open Set Function Metric Module

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.DInvariant.Manifold.CircleSurgery

/-- The plane coordinates of a point of the circle. -/
def circleVector (θ : Circle) :
    EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr (θ : ℂ)

/-- The points of the circle have norm one. -/
theorem norm_circleVector (θ : Circle) : ‖circleVector θ‖ = 1 := by
  rw [circleVector, LinearIsometryEquiv.norm_map, Circle.norm_coe]

/-- The plane coordinates of the circle are smooth. -/
theorem contMDiff_circleVector : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ circleVector :=
  Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe

end FurtherProofs.DInvariant.Manifold.CircleSurgery
