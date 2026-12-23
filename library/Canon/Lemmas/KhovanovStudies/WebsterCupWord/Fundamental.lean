/-
The fundamental colours of type A₂.
-/
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Congruence
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Fundamental cups of `𝔰𝔩₃` along both reduced words

Type `A₂` has two reduced words of the longest element. At a fundamental weight their sequences
differ only by an entry without strands, so a cup or a cap with a fundamental left label is the
same functor for both.

## Main results

* `KhovanovStudies.WebsterCupWord.isCup_iff_sl3`, `KhovanovStudies.WebsterCupWord.isCap_iff_sl3`.
-/

universe v

open CategoryTheory

namespace KhovanovStudies.WebsterCupWord

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {k : Type v} [Field k] {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials (CartanDatum.typeA 2) Q)] {D : ℕ} {l : ℕ}
  {lamPlus : Fin (l + 2) → Fin 2 → ℕ} {j : Fin (l + 1)} {w w' : List (Fin 2)}

/-- At a fundamental weight the two reduced words have the same entries with strands. -/
theorem strandEntries_sl3 {mu : Fin 2 → ℕ} (hmu : mu = ![1, 0] ∨ mu = ![0, 1])
    (hw : (CartanDatum.typeA 2).IsLongestWord w) (hw' : (CartanDatum.typeA 2).IsLongestWord w') :
    strandEntries (extremalSequence (CartanDatum.typeA 2) w fun i => (mu i : ℤ)) =
      strandEntries (extremalSequence (CartanDatum.typeA 2) w' fun i => (mu i : ℤ)) := by
  rcases hmu with rfl | rfl <;>
    rcases (CartanDatum.isLongestWord_typeA_two_iff w).1 hw with rfl | rfl <;>
    rcases (CartanDatum.isLongestWord_typeA_two_iff w').1 hw' with rfl | rfl <;> decide

variable (hmu : lamPlus j.castSucc = ![1, 0] ∨ lamPlus j.castSucc = ![0, 1])
  (hw : (CartanDatum.typeA 2).IsLongestWord w) (hw' : (CartanDatum.typeA 2).IsLongestWord w')

include hmu hw hw'

/-- A fundamental cup of `𝔰𝔩₃` does not depend on the reduced word of the longest element. -/
theorem isCup_iff_sl3
    (Φ : Cat (CartanDatum.typeA 2) Q D (lamPlus ∘ gapSkip j) ⥤
      Cat (CartanDatum.typeA 2) Q D lamPlus) :
    IsCup (CartanDatum.typeA 2) D Q w lamPlus j Φ ↔
      IsCup (CartanDatum.typeA 2) D Q w' lamPlus j Φ :=
  isCup_iff_of_strandEntries (strandEntries_sl3 hmu hw hw') Φ

/-- A fundamental cap of `𝔰𝔩₃` does not depend on the reduced word of the longest element. -/
theorem isCap_iff_sl3
    (Φ : Cat (CartanDatum.typeA 2) Q D lamPlus ⥤
      Cat (CartanDatum.typeA 2) Q D (lamPlus ∘ gapSkip j)) :
    IsCap (CartanDatum.typeA 2) D Q w lamPlus j Φ ↔
      IsCap (CartanDatum.typeA 2) D Q w' lamPlus j Φ :=
  isCap_iff_of_strandEntries (strandEntries_sl3 hmu hw hw') Φ

end KhovanovStudies.WebsterCupWord
