/-
The braid of a positive word in the Artin generators.
-/
import Canon.Lemmas.LawrenceKrammer.WordMatrix

/-!
# The braid of a positive word

`LawrenceKrammer.wordBraid w` is the product of the Artin generators with the indices listed in `w`.
It is the braid that the official `Braid.BraidGroup.mk` assigns to the word with the same letters,
all of them positive.

## Main results

* `Published3.Links.wordBraid_eq_mk`: the two braids agree.
-/

namespace Published3.Links

/-- The braid of a positive word is the official braid of the word whose letters have these indices
and the exponent one. -/
theorem wordBraid_eq_mk {n : ℕ} (w : List (Fin (n - 1))) :
    LawrenceKrammer.wordBraid w =
      Braid.BraidGroup.mk n (FreeGroup.mk (w.map fun i => (i, true))) := by
  induction w with
  | nil => exact (map_one (Braid.BraidGroup.mk n)).symm
  | cons i w ih =>
    rw [LawrenceKrammer.wordBraid_cons, ih, List.map_cons, ← List.singleton_append,
      ← FreeGroup.mul_mk, map_mul]
    rfl

end Published3.Links
