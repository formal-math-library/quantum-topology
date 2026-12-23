/-
The plat word of a braid word is a plat word.
-/
import Canon.Lemmas.Kontsevich.Plat.PlatWord
import Canon.Lemmas.Kontsevich.Plat.WordDatum
import Canon.Lemmas.StrandChord.PlatBase

/-!
# The plat word of a braid word is a plat word

The permutation of the braid of the plat word of a braid word on `N` strands
(`Kontsevich.Plat.platWord`) preserves the parity of the places, so the plat word is a plat word
in the sense of `Kontsevich.Plat.IsPlatWord` (`Kontsevich.Plat.isPlatWord_platWord`).
-/

namespace Kontsevich.Plat

variable {N : ℕ}

/-- The plat word of a braid word is a plat word: the permutation of its braid preserves the
parity of the places. -/
theorem isPlatWord_platWord (w : List (Fin (N - 1) × Bool)) : IsPlatWord (platWord w) :=
  toPerm_platWord_mod_two w

end Kontsevich.Plat
