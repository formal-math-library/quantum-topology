/-
The two terms of the relation `R3KLR1` as foams at general labels.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces

/-!
# The terms of the relation `R3KLR1`

* `FoamCat.tripleFirstA_mem`, `FoamCat.tripleSecondA_mem`: both terms go from the web of the
  relation to itself, for all further sheets.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The web of the relation `R3KLR1` on the points `e + 1`, `1`. -/
def tripleWebA (L : List ℕ) (e : ℕ) : List WebStep :=
  mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e ++ mergeWord (L ++ [1]) e 1 ++ splitWord L 1 e

variable {L : List ℕ} {R : List ℕ}

/-- The web of `R3KLR1` exists when its merges do. -/
theorem wordAct_tripleWebA {e : ℕ} (h2 : 2 ≤ n) (he : e + 1 ≤ n) :
    wordAct (webAct n) (tripleWebA L e) (some (eraseZeros (L ++ [e + 1, 1] ++ R))) =
      some (eraseZeros (L ++ [2, e] ++ R)) := by
  rw [tripleWebA, wordAct_append, wordAct_splitWord' L 1 e (1 :: R) (by simp [add_comm 1 e]),
    wordAct_append, wordAct_mergeWord' (L ++ [1]) e 1 R (by simp) he, wordAct_append,
    wordAct_splitWord' (L ++ [1]) 1 e R (by simp [add_comm 1 e]),
    wordAct_mergeWord' L 1 1 (e :: R) (by simp) h2]
  simp

/-- The first term of `R3KLR1` is a foam. -/
theorem tripleFirstA_mem {e : ℕ} (h2 : 2 ≤ n) :
    tripleFirstA k n L e R ∈ foamCells k n (some (eraseZeros (L ++ [e + 1, 1] ++ R)))
      (tripleWebA L e) (tripleWebA L e) := by
  rw [tripleFirstA]
  split_ifs with he
  swap
  · exact zero_mem _
  have w₁ : wordAct (webAct n) (mergeWord L (e + 1) 1)
      (some (eraseZeros (L ++ [e + 1, 1] ++ R))) = some (eraseZeros (L ++ [1 + 1 + e] ++ R)) := by
    rw [wordAct_mergeWord' L (e + 1) 1 R (by simp) (by omega)]
    simp [show 1 + 1 + e = e + 2 by omega]
  have w₂ : wordAct (webAct n) (splitWord L 2 e ++ mergeWord L (e + 1) 1)
      (some (eraseZeros (L ++ [e + 1, 1] ++ R))) = some (eraseZeros (L ++ [1 + 1] ++ e :: R)) := by
    rw [wordAct_append, w₁, wordAct_splitWord' L 2 e R (by simp)]
    simp
  refine mul_mem_cells (y := mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e ++ squareI L 1 1 e)
    (mul_mem_cells (y := mergeWord L 1 1 ++ splitWord L 1 1 ++ splitWord L 2 e ++
        mergeWord L (e + 1) 1)
      (mul_mem_cells (y := splitWord L 2 e ++ mergeWord L (e + 1) 1)
        (mul_mem_cells (y := mergeWord L 1 1 ++ splitWord L 1 1 ++ splitWord L 2 e ++
            mergeWord L (e + 1) 1)
          (mul_mem_cells (y := mergeWord L 1 1 ++ splitWord (L ++ [1]) 1 e ++ squareI L 1 1 e)
            ?_ ?_) ?_) ?_) ?_) ?_
  · exact whisk_mem _ _ (squareToI_mem L 1 1 e R (by omega)) (by simp [add_comm 1 e])
      (by simp [tripleWebA, squareN]) (by simp)
  · exact placed_mem _ _ (pieceCell_coassoc_mem L 1 1 e R) w₁
      (by simp [splitRight, squareI, add_comm 1 e]) (by simp [splitLeft])
  · exact placed_mem _ _ (pieceCell_cap_mem L 1 1 (e :: R) (by omega)) w₂ (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_cup_mem L 1 1 (e :: R) (by omega)) w₂ (by simp) (by simp)
  · exact placed_mem _ _ (pieceCell_assoc_mem L 1 1 e R) w₁ (by simp [splitLeft])
      (by simp [splitRight, squareI, add_comm 1 e])
  · exact whisk_mem _ _ (squareToN_mem L 1 1 e R (by omega)) (by simp [add_comm 1 e])
      (by simp) (by simp [tripleWebA, squareN])

/-- The second term of `R3KLR1` is a foam. -/
theorem tripleSecondA_mem {f : ℕ} (hf : f + 2 ≤ n) :
    tripleSecondA k L (f + 1) R ∈ foamCells k n (some (eraseZeros (L ++ [f + 2, 1] ++ R)))
      (tripleWebA L (f + 1)) (tripleWebA L (f + 1)) := by
  have hu : Vertex.WeakFits n (.merge f 1) := show f + 1 ≤ n by omega
  have hi := pieceCell_interchange_mem (k := k) (n := n) L (.split 1 1) [] (.merge f 1) R trivial hu
  have w₁ : wordAct (webAct n) (splitWord L 1 (f + 1))
      (some (eraseZeros (L ++ [f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [1] ++ [1 + f, 1] ++ R)) := by
    rw [wordAct_splitWord' L 1 (f + 1) (1 :: R) (by simp [show 1 + (f + 1) = f + 2 by omega])]
    simp [add_comm 1 f]
  have w₂ : wordAct (webAct n) (splitWord L 2 f) (some (eraseZeros (L ++ [f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [1 + 1, f, 1] ++ R)) := by
    rw [wordAct_splitWord' L 2 f (1 :: R) (by simp [add_comm 2 f])]
    simp
  have w₃ : wordAct (webAct n) (mergeWord (L ++ [2]) f 1 ++ splitWord L 2 f)
      (some (eraseZeros (L ++ [f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [1 + 1] ++ (f + 1) :: R)) := by
    rw [wordAct_append, w₂, wordAct_mergeWord' (L ++ [2]) f 1 R (by simp) (by omega)]
    simp
  have wc : wordAct (webAct n) [] (some (eraseZeros (L ++ [f + 2, 1] ++ R))) =
      some (eraseZeros (L ++ [1 + 1 + f] ++ 1 :: R)) := by
    simp [show 1 + 1 + f = f + 2 by omega]
  refine mul_mem_cells
    (y := mergeWord L 1 1 ++ squareN (L ++ [1]) 1 1 f ++ splitWord L 1 (f + 1))
    (mul_mem_cells
      (y := mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1 ++ splitWord L 1 1 ++ splitWord L 2 f)
      (mul_mem_cells
        (y := mergeWord L 1 1 ++ splitWord L 1 1 ++ mergeWord (L ++ [2]) f 1 ++ splitWord L 2 f)
        (mul_mem_cells (y := mergeWord (L ++ [2]) f 1 ++ splitWord L 2 f)
          (mul_mem_cells
            (y := mergeWord L 1 1 ++ splitWord L 1 1 ++ mergeWord (L ++ [2]) f 1 ++
              splitWord L 2 f)
            (mul_mem_cells
              (y := mergeWord L 1 1 ++ mergeWord (L ++ [1, 1]) f 1 ++ splitWord L 1 1 ++
                splitWord L 2 f)
              (mul_mem_cells
                (y := mergeWord L 1 1 ++ squareN (L ++ [1]) 1 1 f ++ splitWord L 1 (f + 1))
                ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact whisk_mem _ _ (squareToN_mem (L ++ [1]) 1 1 f R (by omega)) w₁
      (by simp [tripleWebA, squareI, add_comm 1 f]) (by simp)
  · exact placed_mem _ _ (pieceCell_coassoc_mem L 1 1 f (1 :: R)) wc
      (by simp [splitRight, squareN, add_comm 1 f]) (by simp [splitLeft])
  · exact placed_mem _ _ hi.2 (w₂.trans (by simp [Vertex.input]))
      (by simp [Vertex.word, Vertex.output]) (by simp [Vertex.word, Vertex.input])
  · exact placed_mem _ _ (pieceCell_cap_mem L 1 1 ((f + 1) :: R) (by omega)) w₃ (by simp)
      (by simp)
  · exact placed_mem _ _ (pieceCell_cup_mem L 1 1 ((f + 1) :: R) (by omega)) w₃ (by simp)
      (by simp)
  · exact placed_mem _ _ hi.1 (w₂.trans (by simp [Vertex.input]))
      (by simp [Vertex.word, Vertex.input]) (by simp [Vertex.word, Vertex.output])
  · exact placed_mem _ _ (pieceCell_assoc_mem L 1 1 f (1 :: R)) wc (by simp [splitLeft])
      (by simp [splitRight, squareN, add_comm 1 f])
  · exact whisk_mem _ _ (squareToI_mem (L ++ [1]) 1 1 f R (by omega)) w₁ (by simp)
      (by simp [tripleWebA, squareI, add_comm 1 f])

end FoamCat
