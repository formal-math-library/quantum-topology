/-
Words in the generators of the braid group on five strands: the proofs' version and the official
one.
-/
import Canon.Lemmas.Braid.SixPointKernel

/-!
# Words in the braid group on five strands

`SphereOrbifold.braidWord` sends each of four letters to the corresponding Artin generator; it is
the quotient map of Artin's presentation, `Braid.BraidGroup.mk`, on five strands.

## Main results

* `braidWord_eq_mk`
-/

namespace Published3.Links

/-- The braid of a word in four letters is the official braid on five strands of the same word. -/
theorem braidWord_eq_mk : SphereOrbifold.braidWord = Braid.BraidGroup.mk 5 :=
  FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of

end Published3.Links
