import Canon.Lemmas.SharedLemmasB.ExponentSum

/-!
# The exponent sum of a braid on three strands

A homomorphism from the braid group on three strands to the semidirect product of `ℤ × ℤ` with `ℤ`,
where `ℤ` acts by the powers of a rotation of order six, describes an action of the braids by affine
maps of the plane. `Braid.BraidGroup.toAffineRight` is its component in the factor `ℤ`. This
component is the exponent sum `Braid.BraidGroup.exponentSum` of the braid.

## Main results

* `Published.Links.ExponentSum.toAffineRight_eq`: the two homomorphisms are equal.
-/

namespace Published.Links.ExponentSum

open Braid.BraidGroup

/-- The homomorphism `Braid.BraidGroup.toAffineRight` from the braid group on three strands to the
integers is the exponent sum `Braid.BraidGroup.exponentSum` on three strands. -/
theorem toAffineRight_eq : toAffineRight = exponentSum 3 :=
  SharedLemmasB.toAffineRight_eq_exponentSum

end Published.Links.ExponentSum
