/-
Types of knots in the 3-sphere: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Clasper.KnotVEquivalence
import Canon.Lemmas.Links2.Proofs.Vassiliev.NEquivalence
import Canon.Published2.Knot.SphereType

/-!
# Types of knots in the 3-sphere

The proofs give the type of a knot in the 3-sphere as one of their own knot types.  Under the
bijection of knot types it is the official one.

## Main result

* `Published2.Links.Knot.knotTypeEquiv_sphereKnotType`
-/

open scoped Manifold

namespace Published2.Links.Knot

/-- **Types of knots in the 3-sphere agree.**  The official type of a knot in the 3-sphere
corresponds, under the bijection of knot types, to the type that the proofs give to it. -/
theorem knotTypeEquiv_sphereKnotType
    {P : Fin 0 × Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (K : Clasper.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1) :
    NEquivalence.knotTypeEquiv (Published2.Knot.sphereKnotType K.toLink) = K.sphereKnotType :=
  NEquivalence.knotTypeEquiv_knotType _

end Published2.Links.Knot
