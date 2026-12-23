/-
The sign homomorphism and the sign representation of the Hecke algebra.
-/
import Canon.Lemmas.KazhdanWenzl.ScalarHecke
import Canon.Published3.Hecke.Antisymmetriser

/-!
# The sign homomorphism of the Hecke algebra

The proofs on tensor powers use the algebra homomorphism `T_i ↦ -1` from the Hecke algebra to any
algebra.  For the ground ring it is the official sign representation, and in general it is the sign
representation followed by the structure map of the algebra.

## Main results

* `Published3.Links.SignCharacter.signHom_eq_signRep`: the homomorphism to the ground ring.
* `Published3.Links.SignCharacter.signHom_eq_comp`: the homomorphism to an algebra.
-/

namespace Published3.Links.SignCharacter

open Hecke

variable {k : Type*} [CommRing k] (t : k) (m : ℕ)

/-- The sign homomorphism to the ground ring is the official sign representation. -/
theorem signHom_eq_signRep : HeckeAlgebraB.signHom t k m = signRep t m :=
  rfl

/-- **The sign homomorphism** to an algebra is the official sign representation followed by the
structure map of the algebra. -/
theorem signHom_eq_comp (A : Type*) [Ring A] [Algebra k A] :
    HeckeAlgebraB.signHom t A m = (Algebra.ofId k A).comp (signRep t m) :=
  AlgHom.ext fun x => HeckeAlgebraB.signHom_eq_algebraMap t A m x

end Published3.Links.SignCharacter
