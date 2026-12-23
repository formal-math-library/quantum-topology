/-
Outward conormals along boundary curves: the two forms agree.
-/
import Canon.Lemmas.Knot.SeifertEdgeAnnulus
import Canon.Published3.Geometry.OutwardConormal

/-!
# Outward conormals

The unit conormal along a curve with respect to a field of vectors of space, `Knot.edgeConormal`, is
the official one for the normals at the points of the curve.
-/

namespace Published3.Links.Conormal

/-- **Conormals.** The unit conormal along the curve `c` with respect to the field `ν` is the
official outward conormal along `c`, with the normals `ν (c t)`. -/
theorem edgeConormal_eq (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Knot.edgeConormal ν c t = outwardConormal c (fun s => ν (c s)) t :=
  rfl

end Published3.Links.Conormal
