/-
The webs between which the composite pieces of foams go.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.FoamCalculus.Pieces

/-!
# The webs between which seam crossings of merges, squares and decorations go

* `FoamCat.mergeAssoc_mem`, `FoamCat.mergeCoassoc_mem`: the seam crossings of merges.
* `FoamCat.squareToN_mem`, `FoamCat.squareToI_mem`: the foams between the two squares.
* `FoamCat.facetDecor_mem`: decorations.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

section States

variable (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- A merge behind an arbitrary sequence of labels. -/
theorem wordAct_mergeWord' {o : Option (List ℕ)} (ho : o = some (eraseZeros (L ++ [a, b] ++ R)))
    (h : a + b ≤ n) :
    wordAct (webAct n) (mergeWord L a b) o = some (eraseZeros (L ++ [a + b] ++ R)) :=
  ho ▸ wordAct_mergeWord L a b R h

/-- A split behind an arbitrary sequence of labels. -/
theorem wordAct_splitWord' {o : Option (List ℕ)} (ho : o = some (eraseZeros (L ++ [a + b] ++ R))) :
    wordAct (webAct n) (splitWord L a b) o = some (eraseZeros (L ++ [a, b] ++ R)) :=
  ho ▸ wordAct_splitWord L a b R

/-- The action of two merges, the right one first. -/
theorem wordAct_mergeRight (h : a + b + c ≤ n) :
    wordAct (webAct n) (mergeRight L a b c) (some (eraseZeros (L ++ [a, b, c] ++ R))) =
      some (eraseZeros (L ++ [a + b + c] ++ R)) := by
  rw [mergeRight, wordAct_append, wordAct_mergeWord' (L ++ [a]) b c R (by simp) (by omega),
    wordAct_mergeWord' L a (b + c) R (by simp) (by omega), add_assoc]

/-- The action of two merges, the left one first. -/
theorem wordAct_mergeLeft (h : a + b + c ≤ n) :
    wordAct (webAct n) (mergeLeft L a b c) (some (eraseZeros (L ++ [a, b, c] ++ R))) =
      some (eraseZeros (L ++ [a + b + c] ++ R)) := by
  rw [mergeLeft, wordAct_append, wordAct_mergeWord' L a b (c :: R) (by simp) (by omega),
    wordAct_mergeWord' L (a + b) c R (by simp) (by omega)]

/-- The action of two splits, the left one last. -/
theorem wordAct_splitLeft :
    wordAct (webAct n) (splitLeft L a b c) (some (eraseZeros (L ++ [a + b + c] ++ R))) =
      some (eraseZeros (L ++ [a, b, c] ++ R)) := by
  rw [splitLeft, wordAct_append, wordAct_splitWord,
    wordAct_splitWord' L a b (c :: R) (by simp)]
  simp

/-- The action of two splits, the right one last. -/
theorem wordAct_splitRight :
    wordAct (webAct n) (splitRight L a b c) (some (eraseZeros (L ++ [a + b + c] ++ R))) =
      some (eraseZeros (L ++ [a, b, c] ++ R)) := by
  rw [splitRight, wordAct_append, add_assoc, wordAct_splitWord,
    wordAct_splitWord' (L ++ [a]) b c R (by simp)]
  simp

end States

variable (L : List ℕ) (a b c e : ℕ) (R : List ℕ)

/-- A seam crossing of merges goes from the right merges to the left merges. -/
theorem mergeAssoc_mem (h : a + b + c ≤ n) :
    mergeAssoc k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (mergeRight L a b c) (mergeLeft L a b c) := by
  unfold mergeAssoc
  refine mul_mem_cells (y := mergeLeft L a b c ++ splitWord (L ++ [a]) b c ++
    mergeWord (L ++ [a]) b c) (mul_mem_cells
    (y := mergeLeft L a b c ++ splitRight L a b c ++ mergeRight L a b c) (mul_mem_cells
      (y := mergeLeft L a b c ++ splitLeft L a b c ++ mergeRight L a b c) (mul_mem_cells
        (y := mergeWord L (a + b) c ++ splitWord L (a + b) c ++ mergeRight L a b c) ?_ ?_) ?_) ?_)
    ?_
  · exact placed_mem [] _ (pieceCell_cup_mem L (a + b) c R h) (wordAct_mergeRight L a b c R h)
      (by simp) (by simp)
  · refine placed_mem _ _ (pieceCell_cup_mem L a b (c :: R) (by omega)) ?_ (by simp)
      (by simp [mergeLeft, splitLeft])
    rw [wordAct_append, wordAct_mergeRight L a b c R h, wordAct_splitWord]
    simp
  · exact placed_mem _ _ (pieceCell_assoc_mem L a b c R) (wordAct_mergeRight L a b c R h)
      (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_unzip_mem L a (b + c) R (by omega))
      (wordAct_mergeWord' (L ++ [a]) b c R (o := some (eraseZeros (L ++ [a, b, c] ++ R))) (by simp)
        (by omega) |>.trans (by simp))
      (by simp [splitRight, mergeRight]) (by simp)
  · exact placed_mem _ _ (pieceCell_unzip_mem (L ++ [a]) b c R (by omega))
      (o' := some (eraseZeros ((L ++ [a]) ++ [b, c] ++ R))) (by simp) (by simp) (by simp)

/-- A reverse seam crossing of merges goes from the left merges to the right merges. -/
theorem mergeCoassoc_mem (h : a + b + c ≤ n) :
    mergeCoassoc k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (mergeLeft L a b c) (mergeRight L a b c) := by
  unfold mergeCoassoc
  refine mul_mem_cells (y := mergeRight L a b c ++ splitWord L a b ++ mergeWord L a b)
    (mul_mem_cells (y := mergeRight L a b c ++ splitLeft L a b c ++ mergeLeft L a b c)
      (mul_mem_cells (y := mergeRight L a b c ++ splitRight L a b c ++ mergeLeft L a b c)
        (mul_mem_cells (y := mergeWord L a (b + c) ++ splitWord L a (b + c) ++ mergeLeft L a b c)
          ?_ ?_) ?_) ?_) ?_
  · exact placed_mem [] _ (pieceCell_cup_mem L a (b + c) R (by omega))
      ((wordAct_mergeLeft L a b c R h).trans (by simp [add_assoc])) (by simp) (by simp)
  · refine placed_mem _ _ (pieceCell_cup_mem (L ++ [a]) b c R (by omega)) ?_ (by simp)
      (by simp [mergeRight, splitRight])
    rw [wordAct_append, wordAct_mergeLeft L a b c R h, add_assoc, wordAct_splitWord]
    simp
  · exact placed_mem _ _ (pieceCell_coassoc_mem L a b c R) (wordAct_mergeLeft L a b c R h)
      (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_unzip_mem L (a + b) c R h)
      (wordAct_mergeWord' L a b (c :: R) (o := some (eraseZeros (L ++ [a, b, c] ++ R))) (by simp)
        (by omega) |>.trans (by simp))
      (by simp [splitLeft, mergeLeft]) (by simp)
  · exact placed_mem _ _ (pieceCell_unzip_mem L a b (c :: R) (by omega))
      (o' := some (eraseZeros (L ++ [a, b] ++ (c :: R)))) (by simp) (by simp) (by simp)

/-- The foam from the square `I` to the square `N`. -/
theorem squareToN_mem (h : a + c + e ≤ n) :
    squareToN k L a c e R ∈ foamCells k n (some (eraseZeros (L ++ [c + e, a] ++ R)))
      (squareI L a c e) (squareN L a c e) := by
  unfold squareToN
  refine mul_mem_cells (y := splitWord L c (a + e) ++ mergeRight L c e a ++ splitWord L c e)
    (mul_mem_cells (y := splitWord L c (a + e) ++ mergeLeft L c e a ++ splitWord L c e) ?_ ?_) ?_
  · exact placed_mem _ _ (pieceCell_cup_mem L c e (a :: R) (by omega))
      (o' := some (eraseZeros (L ++ [c + e] ++ (a :: R)))) (by simp) (by simp)
      (by simp [squareI, mergeLeft])
  · exact whisk_mem _ _ (mergeCoassoc_mem L c e a R (by omega))
      (wordAct_splitWord' L c e (a :: R) (o := some (eraseZeros (L ++ [c + e, a] ++ R))) (by simp)
        |>.trans (by simp)) (by simp) (by simp)
  · refine placed_mem _ _ (pieceCell_unzip_mem L c (e + a) R (by omega)) ?_
      (by simp [squareN, mergeRight, Nat.add_comm a e]) (by simp)
    rw [squareN, wordAct_append, wordAct_splitWord' L c e (a :: R) (by simp),
      wordAct_mergeWord' (L ++ [c]) e a R (by simp) (by omega)]
    simp

/-- The foam from the square `N` to the square `I`. -/
theorem squareToI_mem (h : a + c + e ≤ n) :
    squareToI k L a c e R ∈ foamCells k n (some (eraseZeros (L ++ [c + e, a] ++ R)))
      (squareN L a c e) (squareI L a c e) := by
  unfold squareToI
  refine mul_mem_cells (y := splitWord L c (a + e) ++ mergeLeft L c e a ++ splitWord L c e)
    (mul_mem_cells (y := splitWord L c (a + e) ++ mergeRight L c e a ++ splitWord L c e) ?_ ?_) ?_
  · refine placed_mem _ _ (pieceCell_zip_mem L c (e + a) R (by omega)) ?_ (by simp)
      (by simp [squareN, mergeRight, Nat.add_comm a e])
    rw [squareN, wordAct_append, wordAct_splitWord' L c e (a :: R) (by simp),
      wordAct_mergeWord' (L ++ [c]) e a R (by simp) (by omega)]
    simp
  · exact whisk_mem _ _ (mergeAssoc_mem L c e a R (by omega))
      (wordAct_splitWord' L c e (a :: R) (o := some (eraseZeros (L ++ [c + e, a] ++ R))) (by simp)
        |>.trans (by simp)) (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_cap_mem L c e (a :: R) (by omega))
      (o' := some (eraseZeros (L ++ [c + e] ++ (a :: R)))) (by simp)
      (by simp [squareI, mergeLeft]) (by simp)

/-- A decoration is a foam from the empty web to itself. -/
theorem facetDecor_mem (P : MvPolynomial (Fin a) k) :
    facetDecor k L a R P ∈ foamCells k n (some (eraseZeros (L ++ [a] ++ R))) [] [] := by
  refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ?_
  generalize List.finRange a = l
  induction l with
  | nil => exact one_mem_cells _ _
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_mem_cells (pow_mem_cells (pieceCell_dot_mem L a j R) _) ih

end FoamCat
