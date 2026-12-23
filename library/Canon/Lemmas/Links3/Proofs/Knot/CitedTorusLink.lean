import Canon.Lemmas.Links3.Proofs.Knot.TorusLink
import Canon.Published3.Knot.TorusLink

/-!
# Torus links, for the cited notion

* `Published3.Links.TorusLink.equivalent_torusLink`: the torus link on a torus of revolution goes
  over into the official one under inverse stereographic projection, up to isotopy.
-/

open scoped Manifold EuclideanSpace

namespace Published3.Links.TorusLink

/-- The torus links of all types `(p, q)` agree as oriented links in the 3-sphere. -/
theorem equivalent_torusLink (p q : ℤ)
    (e : Fin (Int.gcd p q) ≃ Fin (Canon.Link.torusLink p q).numComponents) :
    (Knot.Link.ofPeriodOne (Canon.Link.torusLink p q) e).toSphere.Equivalent
      (Published3.torusLink p q) :=
  torusLink_agreement p q e

end Published3.Links.TorusLink
