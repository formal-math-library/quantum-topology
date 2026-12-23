/-
Charts of space at a strand of a link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ColumnChart

/-!
# Charts of space at a strand of a link

Over a small disk of the plane around a simple point of its projection a link is a single strand.

## Main definitions

* `FurtherProofs.SingularCube.IsStrandChart`: a chart of space in which a link is the second axis.
* `FurtherProofs.SingularCube.crossDisk`: the plane across this axis.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The map `ψ` is a chart of space that carries the lines parallel to the first axis upwards onto
vertical lines, and in which the link `K` is the second axis. -/
structure IsStrandChart {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop extends IsColumnChart ψ where
  mem_iff : ∀ q, ψ q ∈ K.carrier ↔ q 0 = 0 ∧ q 2 = 0

/-- The plane across the second axis, seen in `ψ`. -/
def crossDisk (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (w : ℂ) :
    EuclideanSpace ℝ (Fin 3) := ψ !₂[w.im, 0, w.re]

end FurtherProofs.SingularCube
