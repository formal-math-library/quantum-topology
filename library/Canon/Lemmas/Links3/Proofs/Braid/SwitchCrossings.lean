import Canon.Lemmas.Braid.TwoStrandColourings
import Canon.Published3.Braid.SwitchCrossings

/-!
# Switching crossings of a braid word: two versions that agree

A proof in the library inverts the exponent signs of the letters of a braid word at the places of a
set.  This is the official operation of switching the crossings at these places.
-/

namespace Published3.Links.SwitchCrossings

/-- The two versions of switching the crossings of a braid word agree. -/
theorem invertLetters_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) (S : Finset (Fin w.length)) :
    Braid.invertLetters w S = switchBraidCrossings w S := by
  refine congrArg List.ofFn (funext fun j => ?_)
  split_ifs <;> rfl

end Published3.Links.SwitchCrossings
