import Canon.Lemmas.Links3.Proofs.Manifold3.TorusPoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.CliffordDiagram

/-!
# The circles of a toroidal grid diagram in the three-sphere

## Main results

* `Published3.Links.GridCircles.lowerGridCircle_eq`: the horizontal circles of a grid diagram are
  circles on the Clifford torus in its official parametrisation.
-/

open FurtherProofs.RationalSurgery.FloerAnalysis.Grid
open scoped Real

namespace Published3.Links.GridCircles

/-- **The horizontal circles of a grid diagram** in the three-sphere: the circle of height `k` is
the image of the circle `S¹ × {exp (2πik/n)}` under the official parametrisation of the Clifford
torus. -/
theorem lowerGridCircle_eq (n : ℕ) (k : Fin (1 + n - 1)) (u : Circle) :
    lowerGridCircle n k u = cliffordTorusMap (u, Circle.exp (2 * π * (k : ℕ) / n)) := by
  rw [← CliffordTorus.cliffordTorusMap_agreement]
  rfl

end Published3.Links.GridCircles
