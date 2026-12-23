import Canon.Lemmas.Braid.ShortCircuitGamma
import Canon.Published3.Braid.ShiftWord

/-!
# Braid words on one more strand

A braid word read on one more strand keeps its letters: no strand is added in front.

## Main results

* `Published3.Links.WordSucc.wordSucc_eq`: the word on one more strand.
-/

namespace Published3.Links.WordSucc

/-- A braid word on `n` strands, read on `n + 1` strands, is the word with no straight strand added
in front and one behind. -/
theorem wordSucc_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Braid.IsShortCircuitClosure.wordSucc w =
      shiftWord 0 ((zero_add n).le.trans n.le_succ) w :=
  List.map_congr_left fun a _ => Prod.ext (Fin.ext (zero_add a.1.val).symm) rfl

end Published3.Links.WordSucc
