import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LowerPieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.TwistClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.LevelSteps

/-!
# The classes of the pieces of the weight filtration

For all levels of the letters of a coloured diagram, the weight filtration has a piece. The maps
from the regular sheaf to this piece are the classes of the closed web for the levels.

## Main definitions

* `FurtherNotions.WebsterWilliamson.pieceTwist I`: the twist of the piece.
* `FurtherNotions.WebsterWilliamson.pieceEquiv c I s`: the maps to the piece as classes of the web.

## Main results

* `FurtherNotions.WebsterWilliamson.two_mul_pieceTwist`: the twist.
* `FurtherNotions.WebsterWilliamson.pieceEquiv_regularShiftEnd`: the classes commute with the Frobenius
  map.
-/

open CategoryTheory WebsterWilliamson QuotientStack Web _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} (I : Levels μ w)

/-- The number of the entries in the first columns of the letters with supports. -/
theorem natCard_signEntries : Nat.card (EntriesIn (signEntries (letterCorner μ w)
    (fun t ↦ (I t : ℕ)) (letterSign w) (-1))) =
      ∑ t, letterSize μ w t * {t | letterSign w t = -1}.indicator (fun t ↦ (I t : ℕ)) t :=
  natCard_kernelEntries (injective_letterCorner μ w) fun t ↦
    (Set.indicator_le_self _ _ t).trans (le_letterSize I t)

/-- The twist of a piece of the weight filtration. -/
def pieceTwist : ℤ :=
  levelTwist (letterSize μ w) (letterSign w) (fun t ↦ (I t : ℕ)) -
    (∑ t, letterSize μ w t * {t | letterSign w t = -1}.indicator (fun t ↦ (I t : ℕ)) t : ℕ)

/-- The twist is half of the shift. -/
theorem two_mul_pieceTwist : 2 * pieceTwist I = -∑ t, (I t : ℤ) * (I t - letterSign w t) :=
  two_mul_levelTwist_sub

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) (s : ℤ)

/-- **The classes of the pieces.** The maps from the regular sheaf to a piece of the weight
filtration are the classes of the closed web for the levels. -/
def pieceEquiv : (regularShift F ℓ _ s ⟶ adicPiece k F ℓ I) ≃ₗ[ℤ_[ℓ]]
    (regularShift F ℓ ((LevelWebs.closed.web I).stack k) s ⟶ constantTwist F ℓ _ (pieceTwist I)) :=
  (levelClass c (injective_letterCorner μ w) (natCard_signEntries I) (sub_add_cancel _ _)
    (le_letterSize I)).trans (levelEquiv c I s (pieceTwist I))

variable {s}

/-- The classes commute with the Frobenius map. -/
theorem pieceEquiv_regularShiftEnd (x : regularShift F ℓ _ s ⟶ adicPiece k F ℓ I) :
    pieceEquiv I c s (regularShiftEnd F ℓ _ s ≫ x) =
      regularShiftEnd F ℓ _ s ≫ pieceEquiv I c s x :=
  (congrArg (levelEquiv c I s _) (levelClass_regularShiftEnd ..)).trans
    (levelEquiv_regularShiftEnd c _)

end FurtherNotions.WebsterWilliamson
