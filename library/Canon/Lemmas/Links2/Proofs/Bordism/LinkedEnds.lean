import Canon.Lemmas.Links2.Proofs.Bordism.Linked
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units

/-!
# The outgoing end of a linked bordism

## Main results

* `Published2.Links.LinkedBordism.toProofs_reparamOut`
-/

open scoped Manifold ContDiff

namespace Published2.Links.LinkedBordism

variable {M N N' : BordismB.ExtendedSurface}

/-- **Another parametrisation of the outgoing boundary.** The comparison `toProofs` of the official
linked bordisms with those of the proofs carries `Published2.LinkedBordism.reparamOut` to
`Canon.LinkedBordism.postcomp`, for every linked bordism and every orientation-preserving
diffeomorphism of surfaces. -/
theorem toProofs_reparamOut (W : Published2.LinkedBordism M N)
    (g : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hg : N.surface.orientation.Preserves N'.surface.orientation g) :
    toProofs (W.reparamOut g hg) =
      (toProofs W).postcomp (T := N.toOther) (T' := N'.toOther) g
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hg) :=
  rfl

end Published2.Links.LinkedBordism
