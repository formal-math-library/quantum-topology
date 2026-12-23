/-
The bracket of a Lie superalgebra as a map from its tensor square, in the proofs and in the official
sense.
-/
import Canon.Lemmas.LieSuper.Kac.GenWeight
import Canon.Published2.LieSuper.BracketHom

/-!
# The bracket of a Lie superalgebra as a map from its tensor square

The proofs on Kac's classification use the bracket as a homomorphism of modules over the even part,
from the tensor square to the Lie superalgebra.  As a linear map it is the official one.

## Main results

* `Published2.Links.LieSuper.coe_bracketHom`: the two maps are equal.
-/

open TensorProduct

namespace Published2.Links.LieSuper

/-- The linear map under the homomorphism of the proofs is the official bracket map, for every Lie
superalgebra over a field of characteristic zero. -/
theorem coe_bracketHom {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
    (g : LieSuperalgebraB K L) :
    (g.bracketHom : L ⊗[K] L →ₗ[K] L) = Published2.LieSuper.bracketHom g :=
  rfl

end Published2.Links.LieSuper
