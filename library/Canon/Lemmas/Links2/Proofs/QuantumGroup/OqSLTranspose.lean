/-
The transposition of the quantum coordinate ring of the special linear group.
-/
import Canon.Lemmas.QuantumMatrix.TransposeHom
import Canon.Published2.OqSL.Transpose

/-!
# The transposition of `O_q(SL_n)`

The proofs use the transposition as an endomorphism.  It is the official automorphism.

## Main results

* `Published2.Links.QuantumMatrixAlgebra.transposeHom_eq`
-/

namespace Published2.Links.QuantumMatrixAlgebra

/-- For all `R`, `q` and `n` the transposition of the proofs, an endomorphism of `O_q(SL_n)`, is the
official automorphism. -/
theorem transposeHom_eq (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ) :
    QuantumGroup.OqSL.transposeHom = (OqSL.transpose R q n).toAlgHom :=
  rfl

end Published2.Links.QuantumMatrixAlgebra
