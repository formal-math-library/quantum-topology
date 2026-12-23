/-
A rung slid past the lowest split of the rung to its right.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.CrossingFoams
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SecondTermBase
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.SlidePieces

/-!
# A rung slid past a split to its right

A rung on the uprights `a`, `b + 1` slides past the split of the upright `c + 1` to its right by
two exchanges of heights. The crossings of rungs of neighbouring colours are the exchanges of the
squares below that split, followed by this slide.

* `FoamCat.rungPastSplit`, `FoamCat.rungPastSplitBack`: the slide and its inverse.
* `FoamCat.slideWords_eRung_split`: it is the general slide of a web past another one.
* `FoamCat.upExchanges_slide`, `FoamCat.downExchanges_slide`: the exchanges of the crossings.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The rung goes up past the split: an exchange of two splits, then of a merge and a split. -/
noncomputable def rungPastSplit (k : Type u) [CommRing k] (L : List ℕ) (a b c : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (mergeWord L a 1) (L ++ [a]) (.interchange (.split 1 b) [] (.split 1 c)) R [] *
    placed k [] L (.interchange (.merge a 1) (eraseZeros [b]) (.split 1 c)) R
      (splitWord (L ++ [a]) 1 b)

/-- The inverse of `rungPastSplit`. -/
noncomputable def rungPastSplitBack (k : Type u) [CommRing k] (L : List ℕ) (a b c : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k [] L (.interchangeInv (.merge a 1) (eraseZeros [b]) (.split 1 c)) R
      (splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord L a 1) (L ++ [a]) (.interchangeInv (.split 1 b) [] (.split 1 c)) R []

variable {L : List ℕ} {a b c : ℕ} {R : List ℕ}

/-- The two slides are foams. -/
theorem rungPastSplit_mem (ha : a + 1 ≤ n) :
    rungPastSplit k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (eRung L a b 1 ++ splitWord (L ++ [a, b + 1]) 1 c)
        (splitWord (L ++ [a + 1, b]) 1 c ++ eRung L a b 1) ∧
      rungPastSplitBack k L a b c R ∈
        foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
          (splitWord (L ++ [a + 1, b]) 1 c ++ eRung L a b 1)
          (eRung L a b 1 ++ splitWord (L ++ [a, b + 1]) 1 c) := by
  have hs := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R
    (by simp only [Vertex.WeakFits]; omega) (by trivial)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_nil, eraseZeros_nil] at hs hm
  constructor
  · exact mul_mem_cells
      (y := mergeWord L a 1 ++ splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
      (placed_mem _ _ hs.1 (by simp [add_comm 1 b, add_comm 1 c])
        (by simp [eRung, add_comm 1 b]) (by simp))
      (placed_mem _ _ hm.1 (wordAct_lowerSplit.trans (by simp [add_comm 1 c]))
        (by simp) (by simp [eRung]))
  · exact mul_mem_cells
      (y := mergeWord L a 1 ++ splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
      (placed_mem _ _ hm.2 (wordAct_lowerSplit.trans (by simp [add_comm 1 c]))
        (by simp [eRung]) (by simp))
      (placed_mem _ _ hs.2 (by simp [add_comm 1 b, add_comm 1 c])
        (by simp) (by simp [eRung, add_comm 1 b]))

/-- The two slides are inverse to each other. -/
theorem rungPastSplit_mul_back (ha : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (eRung L a b 1 ++ splitWord (L ++ [a, b + 1]) 1 c)
        (eRung L a b 1 ++ splitWord (L ++ [a, b + 1]) 1 c)
        (rungPastSplit k L a b c R * rungPastSplitBack k L a b c R) 1 ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (splitWord (L ++ [a + 1, b]) 1 c ++ eRung L a b 1)
        (splitWord (L ++ [a + 1, b]) 1 c ++ eRung L a b 1)
        (rungPastSplitBack k L a b c R * rungPastSplit k L a b c R) 1 := by
  have hs := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R
    (by simp only [Vertex.WeakFits]; omega) (by trivial)
  have is := pieceCell_interchange_mul (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)
  have im := pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R
    (by simp only [Vertex.WeakFits]; omega) (by trivial)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_nil, eraseZeros_nil,
    List.append_assoc, List.cons_append, List.nil_append] at hs hm is im
  have ws : wordAct (webAct n) (splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ a :: 1 :: b :: (1 + c) :: R)) :=
    wordAct_lowerSplit.trans (by simp [add_comm 1 c])
  constructor
  · have e₁ := im.1.whisk [] (splitWord (L ++ [a]) 1 b) ws rfl rfl
    have e₂ := is.1.whisk (mergeWord L a 1) []
      (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
      (by simp [add_comm 1 b, add_comm 1 c]) rfl rfl
    have m₁ := whisk_mem (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (mergeWord L a 1) []
      hs.1 (by simp [add_comm 1 b, add_comm 1 c]) rfl rfl
    have m₂ := whisk_mem (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (mergeWord L a 1) []
      hs.2 (by simp [add_comm 1 b, add_comm 1 c]) rfl rfl
    simp only [rungPastSplit, rungPastSplitBack, placed, eRung, map_mul, map_one, mul_assoc,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      add_comm 1 b] at e₁ e₂ m₁ m₂ ⊢
    have s := (FoamEq.mul_left m₁ e₁).mul_right m₂
    simp only [mul_assoc, one_mul] at s
    exact s.trans e₂
  · have e₁ := is.2.whisk (mergeWord L a 1) []
      (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
      (by simp [add_comm 1 b, add_comm 1 c]) rfl rfl
    have e₂ := im.2.whisk [] (splitWord (L ++ [a]) 1 b) ws rfl rfl
    have m₁ := whisk_mem (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) []
      (splitWord (L ++ [a]) 1 b) hm.2 ws rfl rfl
    have m₂ := whisk_mem (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) []
      (splitWord (L ++ [a]) 1 b) hm.1 ws rfl rfl
    simp only [rungPastSplit, rungPastSplitBack, placed, eRung, map_mul, map_one, mul_assoc,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e₁ e₂ m₁ m₂ ⊢
    have s := (FoamEq.mul_left m₁ e₁).mul_right m₂
    simp only [mul_assoc, one_mul] at s
    exact s.trans e₂

/-- The slide of a rung past the split is the general slide of webs. -/
theorem slideWords_eRung_split (ha : a + 1 ≤ n) :
    slideWords k n (eraseZeros L) (eRung [] a b 1) (eraseZeros [a, b + 1]) [] (eraseZeros R)
        (splitWord [] 1 c) (eraseZeros [c + 1]) =
      rungPastSplit k L a b c R := by
  have au : wordAct (webAct n) (splitWord [a] 1 b) (some (eraseZeros [a, b + 1])) =
      some (eraseZeros [a, 1, b]) := by
    simpa using wordAct_splitWord' (n := n) [a] 1 b [] (by simp [add_comm 1 b])
  have av : wordAct (webAct n) (mergeWord [] a 1) (some (eraseZeros [a, 1, b])) =
      some (eraseZeros [a + 1, b]) := by simpa using wordAct_mergeWord' [] a 1 [b] rfl ha
  have h₁ := slideWords_word (k := k) (n := n) (u := .merge a 1) (v := .split 1 c) ha trivial L
    [] [b] [] [] [] R (p := eraseZeros [a, 1, b]) (q := eraseZeros [c + 1])
    (by simp [Vertex.input]) (by simp [Vertex.input, add_comm 1 c])
  have h₂ := slideWords_word (k := k) (n := n) (u := .split 1 b) (v := .split 1 c) trivial trivial L
    [a] [] [] [] [] R (p := eraseZeros [a, b + 1]) (q := eraseZeros [c + 1])
    (by simp [Vertex.input, add_comm 1 b]) (by simp [Vertex.input, add_comm 1 c])
  have e := slideWords_append_left (k := k) (M := []) (R := eraseZeros R) (L := eraseZeros L)
    (splitWord [] 1 c) (eraseZeros [c + 1]) au av
  simp only [Vertex.word, List.append_nil, List.nil_append, eraseZeros_nil] at h₁ h₂
  rw [h₁, h₂] at e
  simpa [eRung, rungPastSplit, placed, map_shift_mergeWord, map_shift_splitWord] using e

/-- The exchanges after the square: the merges exchange, then the rung slides up. -/
theorem upExchanges_slide (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upSquareWeb L a b c)
      (downWeb L a b c) (upExchanges k L a b c R)
      (whisk k [] (splitWord (L ++ [a, b + 1]) 1 c)
          (placed k [] L (.interchange (.merge a 1) [] (.merge b 1)) (c :: R)
            (splitWord (L ++ [a]) 1 b)) *
        whisk k (mergeWord (L ++ [a + 1]) b 1) [] (rungPastSplit k L a b c R)) := by
  have hs := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    (by simp only [Vertex.WeakFits]; omega) (by simp only [Vertex.WeakFits]; omega)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_nil, eraseZeros_nil,
    List.append_assoc, List.cons_append, List.nil_append] at hs hm
  have wx : wordAct (webAct n) (splitWord (L ++ [a]) 1 b ++ splitWord (L ++ [a, b + 1]) 1 c)
      (some (eraseZeros (L ++ a :: (1 + b) :: (1 + c) :: R))) =
      some (eraseZeros (L ++ a :: 1 :: b :: 1 :: c :: R)) := by
    rw [wordAct_append, wordAct_splitWord' (L ++ [a, b + 1]) 1 c R (by simp [add_comm 1 b]),
      wordAct_splitWord' (L ++ [a]) 1 b (1 :: c :: R) (by simp [add_comm 1 b])]
    simp
  simp only [add_comm 1 b] at hs wx
  have e := (FoamEq.exchange hs.1 wx hm.1).symm
  have mt := (exchangeMergeSplit_mem (k := k) (L := L) (b := b) (c := c) (R := R) ha).1
  simp only [add_comm 1 c] at e
  simp only [upExchanges, rungPastSplit, upSquareWeb, mergesExchangedWeb, squareN, placed, map_mul,
    whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mul_assoc] at e mt ⊢
  have s := e.mul_right mt
  simp only [mul_assoc] at s
  exact s

/-- The exchanges before the square: the rung slides down, then the merges exchange. -/
theorem downExchanges_slide (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
      (upSquareWeb L a b c) (downExchanges k L a b c R)
      (whisk k (mergeWord (L ++ [a + 1]) b 1) [] (rungPastSplitBack k L a b c R) *
        whisk k [] (splitWord (L ++ [a, b + 1]) 1 c)
          (placed k [] L (.interchangeInv (.merge a 1) [] (.merge b 1)) (c :: R)
            (splitWord (L ++ [a]) 1 b))) := by
  have hs := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)
  have hm := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    (by simp only [Vertex.WeakFits]; omega) (by simp only [Vertex.WeakFits]; omega)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_nil, eraseZeros_nil,
    List.append_assoc, List.cons_append, List.nil_append] at hs hm
  have wy : wordAct (webAct n) (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
      (some (eraseZeros (L ++ a :: (1 + b) :: (1 + c) :: R))) =
      some (eraseZeros (L ++ a :: 1 :: b :: 1 :: c :: R)) := by
    have := wordAct_exchangedSplits (n := n) (L := L) (a := a) (b := b) (c := c) (R := R)
    simpa [add_comm 1 b, add_comm 1 c] using this
  simp only [add_comm 1 b] at hs wy
  have e := FoamEq.exchange hs.2 wy hm.2
  have mt := (exchangeMergeSplit_mem (k := k) (L := L) (b := b) (c := c) (R := R) ha).2
  simp only [add_comm 1 c] at e
  simp only [downExchanges, rungPastSplitBack, upSquareWeb, mergesExchangedWeb, squareN, placed,
    map_mul, whisk_whisk, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mul_assoc] at e mt ⊢
  exact FoamEq.mul_left mt e

/-- The crossing from `E_i E_{i+1}` is the square and the exchange, then the slide. -/
theorem crossUpFoam_slide (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c)
      (downWeb L a b c) (crossUpFoam k L a b c R)
      (whisk k [] (splitWord (L ++ [a, b + 1]) 1 c) (squareExchange k L a b (c :: R)) *
        whisk k (mergeWord (L ++ [a + 1]) b 1) [] (rungPastSplit k L a b c R)) := by
  have h := FoamEq.mul_left (upSquare_mem (k := k) (L := L) (a := a) (c := c) (R := R) hb).1
    (upExchanges_slide ha (by omega))
  simp only [crossUpFoam_eq, squareExchange, placed, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, mul_assoc] at h ⊢
  exact h

/-- The crossing from `E_{i+1} E_i` is the slide, then the exchange and the square. -/
theorem crossDownFoam_slide (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
      (upWeb L a b c) (crossDownFoam k L a b c R)
      (whisk k (mergeWord (L ++ [a + 1]) b 1) [] (rungPastSplitBack k L a b c R) *
        whisk k [] (splitWord (L ++ [a, b + 1]) 1 c) (squareExchangeBack k L a b (c :: R))) := by
  have h := (downExchanges_slide (k := k) (L := L) (c := c) (R := R) ha (by omega)).mul_right
    (upSquare_mem (k := k) (L := L) (a := a) (c := c) (R := R) hb).2
  simp only [crossDownFoam_eq, squareExchangeBack, placed, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, mul_assoc] at h ⊢
  exact h

end FoamCat
