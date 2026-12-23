/-
The parts of the crossings of rungs of two neighbouring colours.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces

/-!
# The parts of the crossings of rungs of two neighbouring colours

On the uprights `a`, `b + 1`, `c + 1`, a square on the middle sheet and three exchanges of
heights join the webs `E_i E_{i+1}` and `E_{i+1} E_i`.

* `FoamCat.upWeb`, `FoamCat.downWeb`: the two webs.
* `FoamCat.upExchanges`, `FoamCat.downExchanges`: the exchanges, with
  `FoamCat.downExchanges_mul_upExchanges`.
* `FoamCat.upSquare_mem`: the square.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The web `E_i E_{i+1}` out of the labels `a`, `b + 1`, `c + 1`. -/
def upWeb : List WebStep := eRung L a (b + 1) 1 ++ eRung (L ++ [a]) (b + 1) c 1

/-- The web `E_{i+1} E_i` out of the labels `a`, `b + 1`, `c + 1`. -/
def downWeb : List WebStep := eRung (L ++ [a + 1]) b c 1 ++ eRung L a b 1

/-- The web between the square and the exchanges. -/
def upSquareWeb : List WebStep :=
  mergeWord L a 1 ++ squareN (L ++ [a]) 1 1 b ++ splitWord (L ++ [a, b + 1]) 1 c

/-- The three exchanges of heights after the square. -/
noncomputable def upExchanges (k : Type u) [CommRing k] (L : List ℕ) (a b c : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
      (.interchange (.split 1 b) [] (.split 1 c)) R [] *
    placed k [] L (.interchange (.merge a 1) [] (.merge b 1)) (c :: R)
      (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord (L ++ [a + 1]) b 1) L
      (.interchange (.merge a 1) (eraseZeros [b]) (.split 1 c)) R (splitWord (L ++ [a]) 1 b)

/-- The three exchanges of heights before the square. -/
noncomputable def downExchanges (k : Type u) [CommRing k] (L : List ℕ) (a b c : ℕ)
    (R : List ℕ) : FoamCell k :=
  placed k (mergeWord (L ++ [a + 1]) b 1) L
      (.interchangeInv (.merge a 1) (eraseZeros [b]) (.split 1 c)) R (splitWord (L ++ [a]) 1 b) *
    placed k [] L (.interchangeInv (.merge a 1) [] (.merge b 1)) (c :: R)
      (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) *
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
      (.interchangeInv (.split 1 b) [] (.split 1 c)) R []

/-- The webs after the exchange of the two splits. -/
def splitsExchangedWeb : List WebStep :=
  mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1 ++ splitWord (L ++ [a, 1, b]) 1 c ++
    splitWord (L ++ [a]) 1 b

/-- The webs after the exchanges of the two merges. -/
def mergesExchangedWeb : List WebStep :=
  mergeWord (L ++ [a + 1]) b 1 ++ mergeWord L a 1 ++ splitWord (L ++ [a, 1, b]) 1 c ++
    splitWord (L ++ [a]) 1 b

variable {L a b c R}

/-- The labels below the splits after their exchange. -/
theorem wordAct_exchangedSplits :
    wordAct (webAct n) (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
        (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [a, 1, b, 1] ++ c :: R)) := by
  rw [wordAct_append, wordAct_splitWord' (L ++ [a]) 1 b ((c + 1) :: R) (by simp [add_comm 1 b]),
    wordAct_splitWord' (L ++ [a, 1, b]) 1 c R (by simp [add_comm 1 c])]
  simp

/-- The labels below the lower split. -/
theorem wordAct_lowerSplit :
    wordAct (webAct n) (splitWord (L ++ [a]) 1 b)
        (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [a, 1, b, c + 1] ++ R)) := by
  rw [wordAct_splitWord' (L ++ [a]) 1 b ((c + 1) :: R) (by simp [add_comm 1 b])]
  simp

/-- The exchange of the two splits, in the two directions. -/
theorem exchangeSplits_mem :
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
        (.interchange (.split 1 b) [] (.split 1 c)) R [] ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (upSquareWeb L a b c) (splitsExchangedWeb L a b c) ∧
    placed k (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) (L ++ [a])
        (.interchangeInv (.split 1 b) [] (.split 1 c)) R [] ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (splitsExchangedWeb L a b c) (upSquareWeb L a b c) := by
  have key := pieceCell_interchange_mem (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_nil, eraseZeros_nil] at key
  constructor
  · exact placed_mem _ _ key.1 (by simp [add_comm 1 b, add_comm 1 c])
      (by simp [upSquareWeb, squareN, add_comm 1 b]) (by simp [splitsExchangedWeb])
  · exact placed_mem _ _ key.2 (by simp [add_comm 1 b, add_comm 1 c])
      (by simp [splitsExchangedWeb]) (by simp [upSquareWeb, squareN, add_comm 1 b])

/-- The exchange of the two merges, in the two directions. -/
theorem exchangeMerges_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    placed k [] L (.interchange (.merge a 1) [] (.merge b 1)) (c :: R)
        (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (splitsExchangedWeb L a b c) (mergesExchangedWeb L a b c) ∧
    placed k [] L (.interchangeInv (.merge a 1) [] (.merge b 1)) (c :: R)
        (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (mergesExchangedWeb L a b c) (splitsExchangedWeb L a b c) := by
  have key := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    (by simp only [Vertex.WeakFits]; omega) (by simp only [Vertex.WeakFits]; omega)
  simp only [Vertex.input, Vertex.output, Vertex.word, List.append_nil, eraseZeros_nil] at key
  constructor
  · exact placed_mem _ _ key.1 (wordAct_exchangedSplits.trans (by simp))
      (by simp [splitsExchangedWeb]) (by simp [mergesExchangedWeb])
  · exact placed_mem _ _ key.2 (wordAct_exchangedSplits.trans (by simp))
      (by simp [mergesExchangedWeb]) (by simp [splitsExchangedWeb])

/-- The exchange of the merge and the distant split, in the two directions. -/
theorem exchangeMergeSplit_mem (ha : a + 1 ≤ n) :
    placed k (mergeWord (L ++ [a + 1]) b 1) L
        (.interchange (.merge a 1) (eraseZeros [b]) (.split 1 c)) R (splitWord (L ++ [a]) 1 b) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (mergesExchangedWeb L a b c) (downWeb L a b c) ∧
    placed k (mergeWord (L ++ [a + 1]) b 1) L
        (.interchangeInv (.merge a 1) (eraseZeros [b]) (.split 1 c)) R
        (splitWord (L ++ [a]) 1 b) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (downWeb L a b c) (mergesExchangedWeb L a b c) := by
  have key := pieceCell_interchange_mem (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R
    (by simp only [Vertex.WeakFits]; omega) (by trivial)
  simp only [Vertex.input, Vertex.output, Vertex.word] at key
  constructor
  · exact placed_mem _ _ key.1 (wordAct_lowerSplit.trans (by simp [add_comm 1 c]))
      (by simp [mergesExchangedWeb]) (by simp [downWeb, eRung])
  · exact placed_mem _ _ key.2 (wordAct_lowerSplit.trans (by simp [add_comm 1 c]))
      (by simp [downWeb, eRung]) (by simp [mergesExchangedWeb])

/-- The exchanges after the square are foams. -/
theorem upExchanges_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    upExchanges k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
      (upSquareWeb L a b c) (downWeb L a b c) :=
  mul_mem_cells (mul_mem_cells (exchangeSplits_mem).1 (exchangeMerges_mem ha hb).1)
    (exchangeMergeSplit_mem ha).1

/-- The exchanges before the square are foams. -/
theorem downExchanges_mem (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    downExchanges k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
      (downWeb L a b c) (upSquareWeb L a b c) :=
  mul_mem_cells (mul_mem_cells (exchangeMergeSplit_mem ha).2 (exchangeMerges_mem ha hb).2)
    (exchangeSplits_mem).2

/-- The labels below the square. -/
theorem wordAct_squareBase :
    wordAct (webAct n) (splitWord (L ++ [a, b + 1]) 1 c)
        (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) =
      some (eraseZeros (L ++ [a] ++ [1 + b, 1] ++ c :: R)) := by
  rw [wordAct_splitWord' (L ++ [a, b + 1]) 1 c R (by simp [add_comm 1 c])]
  simp [add_comm 1 b]

/-- The square on the middle sheet goes between the webs `E_i E_{i+1}` and `upSquareWeb`. -/
theorem upSquare_mem (hb : b + 2 ≤ n) :
    whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
        (squareToN k (L ++ [a]) 1 1 b (c :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (upWeb L a b c) (upSquareWeb L a b c) ∧
    whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
        (squareToI k (L ++ [a]) 1 1 b (c :: R)) ∈
      foamCells k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
        (upSquareWeb L a b c) (upWeb L a b c) := by
  constructor
  · exact whisk_mem _ _ (squareToN_mem (L ++ [a]) 1 1 b (c :: R) (by omega)) wordAct_squareBase
      (by simp [upWeb, eRung, squareI, add_comm 1 b]) (by simp [upSquareWeb])
  · exact whisk_mem _ _ (squareToI_mem (L ++ [a]) 1 1 b (c :: R) (by omega)) wordAct_squareBase
      (by simp [upSquareWeb]) (by simp [upWeb, eRung, squareI, add_comm 1 b])

/-- The exchanges before and after the square are inverse on the web `E_{i+1} E_i`. -/
theorem downExchanges_mul_upExchanges (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
      (downWeb L a b c) (downExchanges k L a b c R * upExchanges k L a b c R) 1 := by
  have hs := exchangeSplits_mem (k := k) (n := n) (L := L) (a := a) (b := b) (c := c) (R := R)
  have hm := exchangeMerges_mem (k := k) (L := L) (c := c) (R := R) ha hb
  have ht := exchangeMergeSplit_mem (k := k) (L := L) (b := b) (c := c) (R := R) ha
  have is := ((pieceCell_interchange_mul (k := k) (n := n) (L ++ [a]) (.split 1 b) [] (.split 1 c) R
    (by trivial) (by trivial)).2).whisk
    (mergeWord L a 1 ++ mergeWord (L ++ [a, 1]) b 1) []
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (by simp [Vertex.input, add_comm 1 b, add_comm 1 c])
    (X := splitsExchangedWeb L a b c) (Y := splitsExchangedWeb L a b c)
    (by simp [Vertex.word, Vertex.output, splitsExchangedWeb])
    (by simp [Vertex.word, Vertex.output, splitsExchangedWeb])
  have im := ((pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) [] (.merge b 1) (c :: R)
    (by simp only [Vertex.WeakFits]; omega) (by simp only [Vertex.WeakFits]; omega)).2).whisk
    [] (splitWord (L ++ [a, 1, b]) 1 c ++ splitWord (L ++ [a]) 1 b)
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (wordAct_exchangedSplits.trans (by simp [Vertex.input]))
    (X := mergesExchangedWeb L a b c) (Y := mergesExchangedWeb L a b c)
    (by simp [Vertex.word, Vertex.output, mergesExchangedWeb])
    (by simp [Vertex.word, Vertex.output, mergesExchangedWeb])
  have it := ((pieceCell_interchange_mul (k := k) (n := n) L (.merge a 1) [b] (.split 1 c) R
    (by simp only [Vertex.WeakFits]; omega) (by trivial)).2).whisk
    (mergeWord (L ++ [a + 1]) b 1) (splitWord (L ++ [a]) 1 b)
    (o := some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R)))
    (wordAct_lowerSplit.trans (by simp [Vertex.input, add_comm 1 c]))
    (X := downWeb L a b c) (Y := downWeb L a b c)
    (by simp [Vertex.word, Vertex.output, downWeb, eRung])
    (by simp [Vertex.word, Vertex.output, downWeb, eRung])
  simp only [map_mul, map_one, eraseZeros_nil] at is im it
  have s₁ := (FoamEq.mul_left (mul_mem_cells ht.2 hm.2) is).mul_right (mul_mem_cells hm.1 ht.1)
  have s₂ := (FoamEq.mul_left ht.2 im).mul_right ht.1
  simp only [downExchanges, upExchanges, placed, mul_assoc, one_mul] at s₁ s₂ it ⊢
  exact s₁.trans (s₂.trans it)

end FoamCat
