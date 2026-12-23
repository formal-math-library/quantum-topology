import Canon.Published2.BordismGroup.Signature

/-!
# The signature on the bordism group

The proofs have their own homomorphism from the oriented bordism group of 4-manifolds to the
integers.  It is the official signature homomorphism.

## Main results

* `Published2.Links.Bordism.signatureHom_eq`
* `Published2.Links.Bordism.signature_mk`
-/

open BordismPresentation.Signature

namespace Published2.Links.Bordism

/-- **The signature homomorphism** of the proofs is the official one. -/
theorem signatureHom_eq : signatureHom = Published2.BordismGroup.signature :=
  rfl

/-- The official signature homomorphism takes the class of a closed oriented 4-manifold to the
number of positive squares less the number of negative squares of its rational cup form. -/
theorem signature_mk (M : BordismB.ClosedOrientedManifold 4) :
    Published2.BordismGroup.signature (BordismB.BordismGroup.mk M) =
      (sigPos (fourForm M).toQuadraticMap : ℤ) - sigNeg (fourForm M).toQuadraticMap := by
  rw [← signatureHom_eq, signatureHom_mk, signature_eq_sigPos_sub_sigNeg]

end Published2.Links.Bordism
