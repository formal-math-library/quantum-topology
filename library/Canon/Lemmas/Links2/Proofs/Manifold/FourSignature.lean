/-
The signature of a four-manifold in the bordism group is its signature.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom

/-!
# The signature on bordism classes

For every closed oriented four-manifold, `BordismPresentation.Signature.signature`, which is a
homomorphism on the bordism group, is the signature `Manifold.signature`.

## Main results

* `Published2.Links.Manifold.signature_eq`
-/

open scoped Manifold

namespace Published2.Links.Manifold

/-- The signature used on the bordism group is the signature of the manifold, for every closed
oriented four-manifold. -/
theorem signature_eq (M : BordismB.ClosedOrientedManifold 4) [IsManifold (𝓡 4) 1 M.carrier] :
    BordismPresentation.Signature.signature M = Manifold.signature 1 M.orientation :=
  rfl

end Published2.Links.Manifold
