/-
Composite foams between further sheets.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots
import Canon.Lemmas.FoamCategories.FoamCalculus.SlidePairs
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.Crossing

/-!
# Composite foams between sheets

* `FoamCat.sheeted_mergeCoassoc`, `FoamCat.sheeted_squareToN`, `FoamCat.sheeted_eeCrossing` and
  their companions: composite foams with further sheets around them.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Moving the web of a merge. -/
theorem map_shift_mergeWord (L' L : List ℕ) (a b : ℕ) :
    (mergeWord L a b).map (WebStep.shift (eraseZeros L').length) = mergeWord (L' ++ L) a b := by
  unfold mergeWord
  split_ifs <;> simp [WebStep.shift]

/-- Moving the web of a split. -/
theorem map_shift_splitWord (L' L : List ℕ) (a b : ℕ) :
    (splitWord L a b).map (WebStep.shift (eraseZeros L').length) = splitWord (L' ++ L) a b := by
  unfold splitWord
  split_ifs <;> simp [WebStep.shift]

/-- Sheets around a piece, zeros allowed. -/
theorem sheeted_pieceCell' (L' R' L : List ℕ) (π : FoamPiece) (R : List ℕ) :
    sheeted k (eraseZeros L') (eraseZeros R') (pieceCell k L π R) =
      pieceCell k (L' ++ L) π (R ++ R') := by
  rw [sheeted_pieceCell (zero_notMem_eraseZeros _) (zero_notMem_eraseZeros _)]
  exact pieceCell_congr π (by simp) (by simp)

section Composites

variable (L' R' L : List ℕ) (a b c e : ℕ) (R : List ℕ)

/-- A seam crossing of merges between further sheets. -/
theorem sheeted_mergeAssoc :
    sheeted k (eraseZeros L') (eraseZeros R') (mergeAssoc k L a b c R) =
      mergeAssoc k (L' ++ L) a b c (R ++ R') := by
  simp only [mergeAssoc, placed, map_mul, sheeted_whisk, sheeted_pieceCell', List.map_append,
    mergeRight, mergeLeft, map_shift_mergeWord, map_shift_splitWord, List.map_nil,
    List.append_assoc, List.cons_append]

/-- A reverse seam crossing of merges between further sheets. -/
theorem sheeted_mergeCoassoc :
    sheeted k (eraseZeros L') (eraseZeros R') (mergeCoassoc k L a b c R) =
      mergeCoassoc k (L' ++ L) a b c (R ++ R') := by
  simp only [mergeCoassoc, placed, map_mul, sheeted_whisk, sheeted_pieceCell', List.map_append,
    mergeRight, mergeLeft, map_shift_mergeWord, map_shift_splitWord, List.map_nil,
    List.append_assoc, List.cons_append]

/-- The foam to the square `N` between further sheets. -/
theorem sheeted_squareToN :
    sheeted k (eraseZeros L') (eraseZeros R') (squareToN k L a c e R) =
      squareToN k (L' ++ L) a c e (R ++ R') := by
  simp only [squareToN, squareI, squareN, placed, map_mul, sheeted_whisk, sheeted_pieceCell',
    sheeted_mergeCoassoc, List.map_append, map_shift_mergeWord, map_shift_splitWord, List.map_nil,
    List.append_assoc, List.cons_append]

/-- The foam to the square `I` between further sheets. -/
theorem sheeted_squareToI :
    sheeted k (eraseZeros L') (eraseZeros R') (squareToI k L a c e R) =
      squareToI k (L' ++ L) a c e (R ++ R') := by
  simp only [squareToI, squareI, squareN, placed, map_mul, sheeted_whisk, sheeted_pieceCell',
    sheeted_mergeAssoc, List.map_append, map_shift_mergeWord, map_shift_splitWord, List.map_nil,
    List.append_assoc, List.cons_append]

/-- The crossing of two rungs of one colour between further sheets. -/
theorem sheeted_eeCrossing :
    sheeted k (eraseZeros L') (eraseZeros R') (eeCrossing k L a e R) =
      eeCrossing k (L' ++ L) a e (R ++ R') := by
  simp only [eeCrossing, eeToDigon, eeFromDigon, digonCapCup, placed, map_mul, sheeted_whisk,
    sheeted_pieceCell', sheeted_mergeAssoc, sheeted_mergeCoassoc, List.map_append, mergeRight,
    splitRight, map_shift_mergeWord, map_shift_splitWord, List.map_nil, List.append_assoc,
    List.cons_append]

end Composites

end FoamCat
