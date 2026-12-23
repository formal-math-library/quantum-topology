/-
The operators of the proofs on the tensor powers of the vector comodule and the official ones.
-/
import Canon.Lemmas.VerlindeSL.AlcoveIdem
import Canon.Lemmas.VerlindeSL.Weights
import Canon.Published2.OqSL.PathProjection
import Canon.Published2.OqSL.TorusCharacter

/-!
# Operators on the tensor powers of the vector comodule of `O_q(SL_n)`

The proofs split the tensor powers of the vector comodule by the idempotents of the paths in an
alcove, and they separate the weights by the characters of the diagonal torus.

## Main results

* `Published2.Links.VerlindeSL.alcoveIdem_eq`: the idempotent of a path in the alcove is the path
  projection of its standard tableau;
* `Published2.Links.VerlindeSL.torusChar_eq`: the characters of the torus agree.
-/

noncomputable section

open KazhdanWenzl

namespace Published2.Links.VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- **The idempotent of a path in the alcove is the path projection of its standard tableau.** -/
theorem alcoveIdem_eq (l m : ℕ) (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ) :
    VerlindeSL.alcoveIdem q n l m μ s =
      Published2.OqSL.pathProjection q n (Alc.pathStd n l s) :=
  rfl

variable {n}

/-- **The characters of the diagonal torus agree.** -/
theorem torusChar_eq (a : Fin n → ℂ) (ha : ∏ i, a i = 1) :
    VerlindeSL.torusChar q a ha = Published2.OqSL.torusCharacter q a ha :=
  rfl

end Published2.Links.VerlindeSL
