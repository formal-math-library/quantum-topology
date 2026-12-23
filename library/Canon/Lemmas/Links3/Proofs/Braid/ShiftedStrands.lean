import Canon.Lemmas.JonesApproximation.Locality
import Canon.Published3.Braid.ShiftWord

/-!
# A braid word on neighbouring strands

`JonesRep.shiftWord` moves a braid word to the strands `s, …, s + m - 1` of a braid on `N` strands.

## Main results

* `Published3.Links.ShiftedStrands.shiftWord_eq`: it is the official `Published3.shiftWord`.
-/

namespace Published3.Links.ShiftedStrands

/-- **Agreement.**  The two words are equal. -/
theorem shiftWord_eq {m s N : ℕ} (h : s + m ≤ N) (w : List (Fin (m - 1) × Bool)) :
    JonesRep.shiftWord h w = shiftWord s h w :=
  rfl

end Published3.Links.ShiftedStrands
