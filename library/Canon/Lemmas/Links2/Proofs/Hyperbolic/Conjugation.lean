/-
Complex conjugation as an isometry of hyperbolic 3-space, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Published2.Hyperbolic.Conjugation

/-!
# Complex conjugation

The isometry `(z, t) ↦ (conj z, t)` of the upper half-space of the proofs corresponds to the
official one under the identity of the coordinates.
-/

namespace Published2.Links.Conjugation

/-- **The conjugations agree**: under the isomorphism of the isometry groups of the two upper
half-spaces the official complex conjugation corresponds to that of the proofs. -/
theorem isometryGroupEquiv_conjugation :
    Hyperbolic.isometryGroupEquiv Published2.Hyperbolic.conjugation =
      Canon.UpperHalfSpace3.conjugation :=
  rfl

end Published2.Links.Conjugation
