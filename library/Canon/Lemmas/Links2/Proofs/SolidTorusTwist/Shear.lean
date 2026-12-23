import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RegluingTwist
import Canon.Published2.SolidTorusTwist

/-!
# The twist of a tube used for regluing

The map that turns the disc over each point of the circle by a power of this point is the twist of
the open solid torus.

## Main results

* `Published2.Links.SolidTorusTwist.shear_eq_openTwist`: the two twists are equal.
-/

namespace Published2.Links.SolidTorusTwist

/-- Turning the discs by a power of the point of the circle is the twist of the open solid torus by
the sign in the exponent. -/
theorem shear_eq_openTwist (ε : ℤˣ) :
    Canon.RegluingTwist.shear ε = Published2.SolidTorusTwist.openTwist ε :=
  Diffeomorph.ext fun p => Prod.ext rfl (mul_comm p.2 _)

end Published2.Links.SolidTorusTwist
