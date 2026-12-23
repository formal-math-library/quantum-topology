/-
Three closed curves on the 3-sphere that form the Borromean rings: definitions.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Three curves on the 3-sphere

The unit sphere of `ℝ⁴` has three great 2-spheres `x₀ = 0`, `x₁ = 0`, `x₂ = 0`.  On the great
sphere `x_i = 0` take the closed curve that is the graph of the function `-cos (2θ) / 3` of the
angle `θ` measured from the axis `x_{i+1}` to the axis `x_{i+2}` (indices modulo `3`), with the
coordinate `x₃` as height.  The three curves are disjoint and each is invariant under the changes
of sign of the coordinates `x₀`, `x₁`, `x₂`; on each of the three axes the two curves that cross it
do so at the heights `-1/3` and `1/3`, in the cyclic pattern of the Borromean rings.

* `Knot.borromeanHeight`, `Knot.borromeanRadius`, `Knot.borromeanCurve`: the curves.
* `Knot.signFlipVec`: the change of signs of the first three coordinates.
* `Knot.octant`: the points of the sphere whose first three coordinates are not negative.
-/

open Metric

noncomputable section

namespace Knot

/-- The height `-cos (2θ) / 3` of the point of parameter `θ` on each of the three curves. -/
def borromeanHeight (θ : ℝ) : ℝ := -Real.cos (2 * θ) / 3

/-- The distance `√(1 - h²)` from the point of parameter `θ` to the axis of heights, `h` being its
height. -/
def borromeanRadius (θ : ℝ) : ℝ := Real.sqrt (1 - borromeanHeight θ ^ 2)

/-- Three closed curves on the unit sphere of `ℝ⁴`.  The curve `i` lies in the great sphere
`x_i = 0`; its point of parameter `θ` has the coordinates `r cos θ` and `r sin θ` at the places
`i + 1` and `i + 2` (modulo `3`) and the last coordinate `h = -cos (2θ) / 3`, with
`r = √(1 - h²)`. -/
def borromeanCurve : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 4)
  | 0 => fun θ => !₂[0, borromeanRadius θ * Real.cos θ, borromeanRadius θ * Real.sin θ,
      borromeanHeight θ]
  | 1 => fun θ => !₂[borromeanRadius θ * Real.sin θ, 0, borromeanRadius θ * Real.cos θ,
      borromeanHeight θ]
  | 2 => fun θ => !₂[borromeanRadius θ * Real.cos θ, borromeanRadius θ * Real.sin θ, 0,
      borromeanHeight θ]

/-- The change of the signs of the first three coordinates of `ℝ⁴` by a vector of three signs;
the last coordinate is kept. -/
def signFlipVec (ε : Fin 3 → ℤˣ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[((ε 0 : ℤ) : ℝ) * y 0, ((ε 1 : ℤ) : ℝ) * y 1, ((ε 2 : ℤ) : ℝ) * y 2, y 3]

/-- The octant of the unit sphere of `ℝ⁴` on which the first three coordinates are not
negative. -/
def octant : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {y | ∀ i : Fin 3, 0 ≤ (y : EuclideanSpace ℝ (Fin 4)) i.castSucc}

end Knot
