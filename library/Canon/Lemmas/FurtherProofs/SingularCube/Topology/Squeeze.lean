/-
A contraction of space that carries the picture of a crossing into itself.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture

/-!
# A contraction of the picture of a crossing

## Main definition

* `FurtherProofs.SingularCube.squeeze`: the contraction.
-/

noncomputable section

namespace FurtherProofs.SingularCube

/-- The contraction of space towards the first axis by the factor `δ`, with the heights changed so
that the picture of a crossing is carried into itself. -/
def squeeze (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 - pictureHeight ((p 1 + p 2) / 2) + pictureHeight ((p 2 - p 1) / 2) +
    pictureHeight (δ * ((p 1 + p 2) / 2)) - pictureHeight (δ * ((p 2 - p 1) / 2)), δ * p 1, δ * p 2]

end FurtherProofs.SingularCube
