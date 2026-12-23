/-
The values of the foamation make a 2-functor one of skew Howe type.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation.Foamation
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.GradingShifts
import Canon.Lemmas.FurtherNotions.Foamation.DividedPowers

/-!
# The values of the foamation suffice

A 2-functor with the values of the foamation commutes with the grading shifts and sends the divided
powers to ladders with one rung, so it is a 2-representation of skew Howe type. These exist for both
ways to number the nodes.

* `FurtherNotions.Foamation.isSkewHowe`: the theorem.
* `FurtherNotions.Foamation.exists_isSkewHowe`: existence.
* `FurtherTheory.NodeReversal.isSkewHowe`: the other numbering.
-/

open CategoryTheory Bicategory FoamCat FoamCat.Sl2 FurtherTheory

variable {m N : ℕ} {front : Bool} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}

namespace FurtherNotions.Foamation

/-- **A 2-functor with the values of the foamation is a 2-representation of skew Howe type.** -/
theorem isSkewHowe (h : HasFoamationValues front N Φ) : IsSkewHowe front N Φ where
  __ := h
  shift_comm := SkewHowe.nonempty_shift_comm h
  dividedPower e i l hl _ _ hw t := by
    obtain ⟨ι, hι⟩ := h.images
    have hw' : ladderOf front (KacMoody.plainWord [(e, i, l.label)]) =
      List.replicate l.label (.single l.step) := ladderOf_plainWord hl
    exact hw' ▸ ⟨_, exists_rungIso h hι hl hw t⟩
  dividedPower_zero e i _ _ _ hw hr := isZero_map_dividedPower h e i hr hw

variable (m N) in
/-- A 2-representation of skew Howe type exists for both numberings. -/
theorem exists_isSkewHowe (front : Bool) :
    ∃ Φ : Pseudofunctor (UdotSl ℤ m) (Foam m), IsSkewHowe front N Φ :=
  have := fun a b : Foam m => isIdempotentComplete_foam a b
  ⟨_, isSkewHowe (hasFoamationValues_imageLift front N rfl (IdempotentImage.ofKaroubi _))⟩

end FurtherNotions.Foamation

/-- **Counting the nodes from the other end turns 2-representations numbered from the back into
those numbered from the front, and vice versa.** -/
theorem FurtherTheory.NodeReversal.isSkewHowe (h : IsSkewHowe front N Φ) :
    IsSkewHowe (!front) N ((onUdot m).toPseudofunctor.comp Φ) :=
  FurtherNotions.Foamation.isSkewHowe (hasFoamationValues h.toHasFoamationValues)
