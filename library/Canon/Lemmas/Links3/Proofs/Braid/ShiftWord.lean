import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Stabilisation
import Canon.Published3.Braid.ShiftWord

/-!
# A braid word read on one strand more

`Canon.BraidWord.addInnermost` reads a braid word on one strand more. This is the word
`Published3.shiftWord` with no strand added in front.

## Main results

* `Published3.Links.ShiftWord.addInnermost_eq`
-/

namespace Published3.Links.ShiftWord

/-- **One strand more.** A word read on one strand more is the word with no strand added in front
and one at the end. -/
theorem addInnermost_eq {k : ℕ} (w : Canon.BraidWord (k + 1)) :
    Canon.BraidWord.addInnermost w = shiftWord 0 (by omega : 0 + (k + 1) ≤ k + 2) w := by
  simp only [Canon.BraidWord.addInnermost, shiftWord, zero_add]

end Published3.Links.ShiftWord
