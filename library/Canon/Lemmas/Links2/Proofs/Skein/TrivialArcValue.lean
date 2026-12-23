/-
The value of a small arc at an edge of the bigon.
-/
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.StateSum
import Canon.Published2.StatedSkein.ArcValue

/-!
# The value of a small arc at an edge of the bigon

In the proof that state sums define an invariant of stated tangles in the bigon, a small arc at the
right edge counts as a scalar that depends on its two states.  It is the value of a trivial arc in
the stated skein module.

## Main result

* `Published2.Links.Skein.capValue_eq`
-/

namespace Published2.Links.Skein

/-- **The scalar of a small arc** with the state `a` on its higher and `b` on its lower end, in the
state sums of the bigon, is the value of a trivial arc with these states, for every unit `u` of the
ring, the parameter `q^(1/2)` of the skein relations. -/
theorem capValue_eq {R : Type*} [CommRing R] (u : Rˣ) (a b : ℤˣ) :
    Canon.Skein.BigonSkeinAlgebra.capValue u a b =
      Published2.StatedSkein.trivialArcValue u a b := by
  simp only [Published2.StatedSkein.trivialArcValue, _root_.Skein.arcCoeff,
    Canon.Skein.BigonSkeinAlgebra.capValue, Units.val_pow_eq_pow_val]

end Published2.Links.Skein
