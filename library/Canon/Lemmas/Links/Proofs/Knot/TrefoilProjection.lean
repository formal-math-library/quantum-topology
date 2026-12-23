import Canon.Knot.Standard
import Canon.Lemmas.Knot.TrefoilProjection

/-!
# The coordinates of the trefoil

The three functions `TrefoilProjection.x`, `TrefoilProjection.y` and `TrefoilProjection.z` of a
real parameter are the coordinates of the curve of the trefoil `Knot.leftTrefoil`, which winds twice
around the axis of a torus of revolution and three times around its core.

## Main results

* `Published.Links.TrefoilProjection.x_eq`: the first coordinate.
* `Published.Links.TrefoilProjection.leftTrefoil_apply`: the curve.
-/

noncomputable section

namespace Published.Links.TrefoilProjection

/-- **The first coordinate of the trefoil.** The function `TrefoilProjection.x` is the first
coordinate of the curve of `Knot.leftTrefoil`. -/
theorem x_eq (t : ℝ) : _root_.TrefoilProjection.x t = Knot.leftTrefoil 0 t 0 :=
  rfl

/-- The curve of `Knot.leftTrefoil` is the curve with the coordinates `TrefoilProjection.x`,
`TrefoilProjection.y` and `TrefoilProjection.z`. -/
theorem leftTrefoil_apply (t : ℝ) : Knot.leftTrefoil 0 t =
    !₂[_root_.TrefoilProjection.x t, _root_.TrefoilProjection.y t, _root_.TrefoilProjection.z t] :=
  rfl

end Published.Links.TrefoilProjection
