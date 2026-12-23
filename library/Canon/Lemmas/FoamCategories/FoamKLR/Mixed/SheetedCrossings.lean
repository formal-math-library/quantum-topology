/-
Crossings of rungs with further sheets around them.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarColour

/-!
# Crossings of rungs with further sheets around them

* `FoamCat.sheeted_placed`: a placed piece with sheets around it.
* `FoamCat.sheeted_crossSameFoam`, `FoamCat.sheeted_crossUpFoam`,
  `FoamCat.sheeted_crossDownFoam`, `FoamCat.sheeted_crossFarFoam`: the crossings.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k]

/-- A placed piece with sheets around it. -/
theorem sheeted_placed (L' R' : List ℕ) (u : List WebStep) (L : List ℕ) (π : FoamPiece)
    (R : List ℕ) (v : List WebStep) :
    sheeted k (eraseZeros L') (eraseZeros R') (placed k u L π R v) =
      placed k (u.map (WebStep.shift (eraseZeros L').length)) (L' ++ L) π (R ++ R')
        (v.map (WebStep.shift (eraseZeros L').length)) := by
  rw [placed, sheeted_whisk, sheeted_pieceCell', placed]

variable (L : List ℕ) (a b c d : ℕ) (R L' R' : List ℕ)

/-- The crossing of one colour with sheets around it. -/
theorem sheeted_crossSameFoam :
    sheeted k (eraseZeros L') (eraseZeros R') (crossSameFoam k L a b R) =
      crossSameFoam k (L' ++ L) a b (R ++ R') := by
  simp only [crossSameFoam, mergeRight, splitRight, map_mul,
    sheeted_whisk, sheeted_placed, sheeted_pieceCell', sheeted_mergeAssoc, sheeted_mergeCoassoc,
    map_shift_mergeWord, map_shift_splitWord,
    List.map_append, List.map_nil, List.append_assoc, List.cons_append]

/-- The crossing to a neighbouring colour to the right with sheets around it. -/
theorem sheeted_crossUpFoam :
    sheeted k (eraseZeros L') (eraseZeros R') (crossUpFoam k L a b c R) =
      crossUpFoam k (L' ++ L) a b c (R ++ R') := by
  simp only [crossUpFoam, map_mul, sheeted_whisk, sheeted_placed, sheeted_squareToN,
    map_shift_mergeWord, map_shift_splitWord,
    List.map_append, List.map_nil, List.append_assoc, List.cons_append]

/-- The crossing to a neighbouring colour to the left with sheets around it. -/
theorem sheeted_crossDownFoam :
    sheeted k (eraseZeros L') (eraseZeros R') (crossDownFoam k L a b c R) =
      crossDownFoam k (L' ++ L) a b c (R ++ R') := by
  simp only [crossDownFoam, map_mul, sheeted_whisk, sheeted_placed, sheeted_squareToI,
    map_shift_mergeWord, map_shift_splitWord,
    List.map_append, List.map_nil, List.append_assoc, List.cons_append]

/-- The crossings of distant colours with sheets around them. -/
theorem sheeted_crossFarFoam (K : List ℕ) :
    sheeted k (eraseZeros L') (eraseZeros R') (crossFarFoam k L a b c d R K) =
        crossFarFoam k (L' ++ L) a b c d (R ++ R') K ∧
      sheeted k (eraseZeros L') (eraseZeros R') (crossFarInvFoam k L a b c d R K) =
        crossFarInvFoam k (L' ++ L) a b c d (R ++ R') K := by
  constructor <;>
    simp only [crossFarFoam, crossFarInvFoam, map_mul, sheeted_placed, map_shift_mergeWord,
      map_shift_splitWord, List.map_append, List.map_nil, List.append_assoc, List.cons_append]

end FoamCat
