import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Published3.Knot.SolidTorusMap

/-!
# The solid torus of a tube of a knot

The map `Knot.Tube.solidTorus` of the standard solid torus onto the closed tubular neighbourhood of
a knot in the 3-sphere is the map `Published3.solidTorusMap`, which is defined for the components of
links in all 3-manifolds.

## Main result

* `solidTorus_agreement`
-/

open scoped Manifold

namespace Published3.Links.Knot

/-- **The solid tori agree**: for a tube `T` of a knot in the 3-sphere the parametrisation
`Knot.Tube.solidTorus` of the closed tubular neighbourhood is the official one. -/
theorem solidTorus_agreement
    {K : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : _root_.Knot.Tube K) : T.solidTorus = Published3.solidTorusMap T 0 :=
  rfl

end Published3.Links.Knot
