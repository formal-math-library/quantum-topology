import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Lattice
import Canon.Published2.KauffmanBracket.UnknotValue

/-!
# The value of a loop beside a pretzel link

The proofs on pretzel links give the loop that bounds a disc its value as a polynomial in two
variables.  It is the constant polynomial at the official value of the unknot.

## Main result

* `Published2.Links.PretzelTwoThree.loopValue_eq`
-/

open Polynomial

namespace Published2.Links.PretzelTwoThree

/-- **The value of a loop** of the proofs is the official value of the unknot, as a constant
polynomial in the two variables. -/
theorem loopValue_eq {R : Type*} [CommRing R] (A : Rˣ) :
    Canon.PretzelTwoThree.loopValue A = C (C (KauffmanBracket.unknotValue A)) :=
  rfl

end Published2.Links.PretzelTwoThree
