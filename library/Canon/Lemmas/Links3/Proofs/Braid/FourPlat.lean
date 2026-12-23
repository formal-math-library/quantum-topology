/-
The letters of a rational tangle are the braid word of a 4-plat.
-/
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlatWord
import Canon.Published3.Braid.FourPlat

/-!
# The crossings of a rational tangle as a 4-plat

`Canon.UnorientedVirtualTangleDiagram.rationalPlatWord` lists the crossings of a rational tangle as
letters of a braid on four strands, the innermost one first.  Read from the outermost crossing in,
this is the braid word of the 4-plat whose coefficients are the negatives of those of the tangle.

## Main results

* `Published3.Links.FourPlat.reverse_rationalPlatWord`: the tangles whose outermost band is
  horizontal.
* `Published3.Links.FourPlat.reverse_rationalPlatWord_false`: those with a vertical outermost band.
-/

open Canon.UnorientedVirtualTangleDiagram

namespace Published3.Links.FourPlat

/-- A horizontal band has the letters of the second generator. -/
theorem bandLetters_true (a : ℤ) :
    bandLetters true a = List.replicate (-a).natAbs (1, decide (0 ≤ -a)) := by
  simp [bandLetters, ← decide_not]

/-- A vertical band has the letters of the first generator. -/
theorem bandLetters_false (a : ℤ) :
    bandLetters false a = List.replicate (-a).natAbs (0, decide (-a ≤ 0)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rfl
  · simp [bandLetters, lt_iff_le_and_ne, ha.symm]

/-- **The letters of a rational tangle**, from the outermost crossing in, are the braid word of the
4-plat with the opposite coefficients. -/
theorem reverse_rationalPlatWord : ∀ l : List ℤ,
    (rationalPlatWord true l).reverse = fourPlatWord (l.map (- ·))
  | [] => rfl
  | [a] => by
    rw [rationalPlatWord, rationalPlatWord, bandLetters_true]
    simp [fourPlatWord]
  | a :: b :: l => by
    rw [rationalPlatWord, rationalPlatWord, bandLetters_true, Bool.not_true, bandLetters_false,
      List.map_cons, List.map_cons, fourPlatWord, ← reverse_rationalPlatWord l]
    simp

/-- The letters of a rational tangle whose outermost band is vertical. -/
theorem reverse_rationalPlatWord_false (l : List ℤ) :
    (rationalPlatWord false l).reverse = fourPlatWord (0 :: l.map (- ·)) := by
  simpa [rationalPlatWord, bandLetters] using reverse_rationalPlatWord (0 :: l)

end Published3.Links.FourPlat
