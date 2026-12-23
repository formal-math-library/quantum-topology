import Canon.Lemmas.KacMoody.Lowest.Bend
import Canon.Published3.KacMoody.AdjointSequence

/-!
# Words read backwards in the 2-category of Khovanov and Lauda

The proof that bends the words of the 2-category of Khovanov and Lauda reads a word backwards with
the signs of its letters changed.  This is the official signed sequence of the adjoint.

## Main results

* `Published3.Links.flipWord_eq`: the two words are equal.
-/

universe u

namespace Published3.Links

/-- The word of the letters of `y` with changed signs, read backwards, is the official signed
sequence of the adjoint. -/
theorem flipWord_eq {I : Type u} (y : List (KacMoody.Letter I)) :
    KacMoody.flipWord y = adjointSequence y :=
  rfl

end Published3.Links
