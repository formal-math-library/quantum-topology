/-
The twists of the open solid torus in the proofs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Published2.SolidTorusTwist

/-!
# Twists of the open solid torus

The `k`-fold twist `Canon.discTwist` of the proofs and the official twist
`Published2.SolidTorusTwist.openTwist` of the open solid torus `S¹ × ℂ` are the same diffeomorphism.

## Main statement

* `Published2.Links.Tube.discTwist_eq_openTwist`
-/

namespace Published2.Links.Tube

/-- The `k`-fold twist of the open solid torus in the proofs is the official one, for every `k`. -/
theorem discTwist_eq_openTwist (k : ℤ) : Canon.discTwist k = SolidTorusTwist.openTwist k := rfl

end Published2.Links.Tube
