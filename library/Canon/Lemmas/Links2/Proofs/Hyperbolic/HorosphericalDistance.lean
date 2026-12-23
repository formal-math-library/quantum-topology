import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusp
import Canon.Published2.Cusp.Parabolic

/-!
# Distances along horospheres

The proofs about cusp neighbourhoods and the official files have a model of hyperbolic 3-space
each. In both models the distance of two points along a horosphere is computed from their
hyperbolic distance. The isometry of the models carries one to the other.
-/

namespace Published2.Links.HorosphericalDistance

open Hyperbolic.UpperHalfSpace (toOther)

/-- **The horospherical distances agree**: for any two points of hyperbolic 3-space the distance of
the proofs along a horosphere is the official one. -/
theorem horosphericalDist_toOther (p q : Hyperbolic.UpperHalfSpace) :
    Canon.UpperHalfSpace3.horosphericalDist (toOther p) (toOther q) =
      Published2.Parabolic.horosphericalDist p q :=
  congrArg (fun d => 2 * Real.sinh (d / 2)) (toOther.dist_eq p q)

end Published2.Links.HorosphericalDistance
