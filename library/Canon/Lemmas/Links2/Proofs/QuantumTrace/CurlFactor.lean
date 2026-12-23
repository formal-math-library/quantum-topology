/-
The factor of a curl in the matrices of a biangle.
-/
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.BiangleValue
import Canon.Published2.KauffmanBracket.Diagram

/-!
# The factor of a curl in the matrices of a biangle

The matrices of the quantum trace of a biangle smooth the crossings with the weights `ω⁻²` and
`ω²`.  A curl multiplies them by the official curl factor of the Kauffman bracket at `A = ω⁻²`.

## Main results

* `Published2.Links.QuantumTrace.curlFactor_eq`
-/

namespace Published2.Links.QuantumTrace

/-- **The curl factor.**  The factor of a curl of the proofs is the official curl factor `-A³` of
the Kauffman bracket at `A = ω⁻²`. -/
theorem curlFactor_eq {R : Type*} [CommRing R] (ω : Rˣ) :
    Canon.QuantumTrace.curlFactor ω = Published2.KauffmanBracket.curlFactor (ω ^ 2)⁻¹ :=
  rfl

end Published2.Links.QuantumTrace
