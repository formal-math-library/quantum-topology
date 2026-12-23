import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FusionCount
import Canon.TuraevViro.Admissible

/-!
# Admissible triples of even colours

For the level `2 m + 1` the proofs count the admissible triples of even colours `2 a`, `2 b`, `2 c`
by a number `0` or `1` that depends on the halves.  It is one exactly for the official admissible
triples.

## Main result

* `Published2.Links.EvenTriple.evenTriple_eq`
-/

namespace Published2.Links.EvenTriple

/-- **The number of an admissible triple of even colours** is one if the triple is officially
admissible at the level `2 m + 1`, and zero if not. -/
theorem evenTriple_eq (K : Type*) [Field K] (m a b c : ℕ) :
    Canon.EvenFusion.evenTriple K m a b c =
      if TuraevViro.Admissible (2 * m + 1) (2 * a) (2 * b) (2 * c) then 1 else 0 := by
  unfold Canon.EvenFusion.evenTriple
  refine if_congr ?_ rfl rfl
  rw [TuraevViro.Admissible, Nat.even_iff]
  omega

end Published2.Links.EvenTriple
