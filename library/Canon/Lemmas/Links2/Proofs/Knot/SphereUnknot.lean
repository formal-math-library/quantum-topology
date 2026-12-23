/-
The great circle of the 3-sphere as a knot and the official standard unknot.
-/
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Manifold3.UnknotDiagram

/-!
# The standard unknot of the 3-sphere

The proofs about Heegaard diagrams use the great circle `t ↦ (cos t, sin t, 0, 0)`, a parametrised
knot of the 3-sphere.  The official standard unknot is a subset of the 3-sphere.  It is the image of
the knot of the proofs, and every knot with this image is equivalent to the knot of the proofs.

## Main results

* `Published2.Links.SphereUnknot.carrier_unknot`: the image is the official standard unknot.
* `Published2.Links.SphereUnknot.unorientedEquivalent_unknot`: all its parametrisations are
  equivalent.
-/

open Metric
open scoped Manifold

namespace Published2.Links.SphereUnknot

/-- The image of the great circle of the proofs is the official standard unknot of the 3-sphere. -/
theorem carrier_unknot : Manifold3.UnknotDiagram.unknot.carrier = Knot.sphereUnknot :=
  Set.ext Manifold3.UnknotDiagram.mem_carrier_unknot_iff

/-- A parametrised knot of the 3-sphere whose image is the official standard unknot is equivalent,
as an unoriented knot, to the great circle of the proofs. -/
theorem unorientedEquivalent_unknot
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.carrier = Knot.sphereUnknot) :
    K.UnorientedEquivalent Manifold3.UnknotDiagram.unknot :=
  Knot.Link.unorientedEquivalent_of_carrier_eq_sphere _ _ (hK.trans carrier_unknot.symm)

end Published2.Links.SphereUnknot
