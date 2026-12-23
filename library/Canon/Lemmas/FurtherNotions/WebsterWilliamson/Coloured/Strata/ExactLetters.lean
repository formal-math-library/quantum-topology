import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.NegativeLetters
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.PositiveLetters

/-!
# Exactness of the maps of the letters

The maps of a letter of a coloured diagram are exact on a nonempty part of the complement of every
open substack that contains the open cell of this letter. For a positive letter this is a part where
all square blocks have constant ranks.

## Main result

* `FurtherNotions.WebsterWilliamson.exists_isExactFamily_wordArrow`
-/

universe w

open CategoryTheory WebsterWilliamson QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) (hN : ClosedBaseChange (∑ r, μ r) k F ℓ) (t : Fin w.length)

/-- The maps of a letter are exact on a part of the complement of an open substack that contains the
open cell of the letter. -/
theorem exists_isExactFamily_wordArrow {U : OpenPart ((colouredWeb μ w).stack k)}
    (hU : (_root_.WebsterWilliamson.letterCell μ w t k).1 ≤ U.1) (hU' : U.1 ≠ ⊤) :
    ∃ V : OpenPart _, ¬ V.1 ≤ U.1 ∧
      ∀ j, IsExactFamily (closedCohomology F O U V (w.get t).2 j) (wordArrow O c hN t) := by
  obtain ht | ht := Bool.eq_false_or_eq_true (w.get t).2
  · exact exists_isExactFamily_wordArrow_of_eq_true O ht hU hU'
  · exact exists_isExactFamily_wordArrow_of_eq_false O ht hU hU'

end FurtherNotions.WebsterWilliamson
