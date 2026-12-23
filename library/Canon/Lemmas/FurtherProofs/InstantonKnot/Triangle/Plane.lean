/-
The projective plane less a torus, as a family of solid tori over the circle.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Handle

/-!
# The projective plane less a torus

The points of the projective plane whose three coordinates have equal length form a torus.  Its
complement has a function `angle` to the circle with three special values, the cube roots of one.
Between two of these values the levels are solid tori about the points of one coordinate line, and
from one arc to the next they are glued by the turn of order three, as in a triangle of surgeries.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.angle`: the function.
* `FurtherProofs.InstantonKnot.Circuit.tube`: the coordinates of the solid tori.
-/

open scoped ComplexConjugate
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- The cube roots of one. -/
def root (k : Fin 3) : Circle := Circle.exp (2 * Real.pi * k / 3)

/-- The part of a homogeneous coordinate in the squared length. -/
def share (k : Fin 3) (p : ProjectivePlane) : ℝ := (pairing p (k, k)).re

/-- A measure for the difference of the lengths of the three coordinates. -/
def imbalance (p : ProjectivePlane) : ℂ := ∑ k, ((1 - share k p) ^ 2 : ℝ) * (root k : ℂ)

/-- The function to the circle. -/
def angle (p : ProjectivePlane) : Circle := direction (-imbalance p)

/-- The coordinates of the solid tori about the line `k`. -/
def tube (k : Fin 3) (p : ProjectivePlane) : Circle × ℂ :=
  (direction (pairing p (k + 1, k + 2)),
    (√(share (k + 1) p) / ‖imbalance p‖ : ℝ) * pairing p (k, k + 2))

/-- The arc over which the levels are solid tori about the line `k`. -/
def arc (k : Fin 3) : Set Circle := {z | ((z : ℂ) * conj (root k : ℂ)).re < -1 / 2}

end FurtherProofs.InstantonKnot.Circuit
