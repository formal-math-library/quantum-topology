/-
Presented spheres and framed charts: the objects of the sum principle.
-/
import Canon.Knot.Standard
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Presented spheres and framed charts

The sum principle cuts a knot of `ℝ³` along a sphere that it crosses twice.  Two predicates fix
the form in which the sphere and the knot enter.

* `Knot.IsPresentedSphere S`: the set `S` is the image of the unit sphere under a homeomorphism
  of `ℝ³` that is an orientation-preserving diffeomorphism off the origin, and the image of the
  origin can be prescribed in a nonempty open set.  A smooth sphere of `ℝ³` is of this kind by the
  smooth Schoenflies theorem; the exceptional point is the centre of the radial structure of the
  ball that the sphere bounds, and the freedom in its position lets it avoid a given knot.
* `Knot.IsFramedChart S j τ`: the closed curve `j` crosses `S` exactly at the two parameters with
  `cos t = 0`, and `τ` is a smooth orientation-preserving embedding of `ℝ³` into itself that
  flattens `S` to the plane `x = 0` and carries the unit circle to `j` near the two crossings.
  The image of the unit circle under `τ` is then a closed curve through the two crossing points,
  and its two halves close up the two halves of `j`.
-/

open scoped ContDiff

namespace Knot

/-- The set `S` of `ℝ³` is a *presented sphere*: there is a nonempty open set `O` such that for
every point `p₀` of `O` some homeomorphism `H` of `ℝ³` sends the origin to `p₀` and the unit
sphere onto `S`, and is smooth with positive Jacobian determinant off the origin. -/
def IsPresentedSphere (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ O : Set (EuclideanSpace ℝ (Fin 3)), IsOpen O ∧ O.Nonempty ∧ ∀ p₀ ∈ O,
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), H 0 = p₀ ∧
      H '' Metric.sphere 0 1 = S ∧ ContDiffOn ℝ ∞ H {0}ᶜ ∧
      ∀ x, x ≠ 0 → 0 < (fderiv ℝ H x).det

/-- The map `τ` is a *framed chart* of the closed curve `j` at the set `S`: it is a smooth
injective map of `ℝ³` into itself with positive Jacobian determinant, the points that it sends
into `S` are those of the plane `x = 0`, the curve `j` is the image under `τ` of the unit circle
`t ↦ (cos t, sin t, 0)` at the parameters with `|cos t| < η`, for some `η > 0`, and `j` meets `S`
only at the parameters with `cos t = 0`. -/
def IsFramedChart (S : Set (EuclideanSpace ℝ (Fin 3))) (j : ℝ → EuclideanSpace ℝ (Fin 3))
    (τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ τ ∧ Function.Injective τ ∧ (∀ x, 0 < (fderiv ℝ τ x).det) ∧
    (∀ x, τ x ∈ S ↔ x 0 = 0) ∧
    (∃ η > 0, ∀ t, |Real.cos t| < η → j t = τ (unknotCurve t)) ∧
    ∀ t, j t ∈ S → Real.cos t = 0

end Knot
