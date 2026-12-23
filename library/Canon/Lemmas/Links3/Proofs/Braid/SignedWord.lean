import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Trace
import Canon.Published3.Braid.SignedWord

/-!
# The positive braid word of a list of generators

`Canon.BraidWord.positive l` is the braid word with the letters `l`, all of them positive. It is the
official positive braid word.

## Main results

* `Published3.Links.SignedWord.positive_eq`: the two words agree.
-/

namespace Published3.Links.SignedWord

variable {n : ℕ} (l : List (Fin (n - 1)))

/-- The two positive braid words of a list of generators agree. -/
theorem positive_eq : Canon.BraidWord.positive l = Published3.positiveBraidWord l :=
  rfl

end Published3.Links.SignedWord
