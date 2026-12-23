/-
A thin rung passes a thick rung of the neighbouring colour.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.Crossings
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.RungMerge

/-!
# A thin rung past a thick rung of the neighbouring colour

* `FoamCat.thickUp`: a rung `1` of the left colour passes the rung `r` of the right colour that
  stands on the middle label `1`: an unzip and an exchange of heights.
* `FoamCat.thickDown`: a rung `1` of the right colour passes the rung `r` of the left colour
  that empties the left upright: an exchange of heights and a square.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ}

/-- The rung of the left colour moves below the thick rung of the right colour, on the uprights
`p`, `1`, `r + e`. -/
noncomputable def thickUp (L : List ℕ) (p r e : ℕ) (R : List ℕ) : FoamCell k :=
  placed k (mergeWord L p 1) (L ++ [p]) (.unzip 1 r) (e :: R) (splitWord (L ++ [p, 1]) r e) *
    swapDown k L (.merge p 1) [] (.split r e) R

/-- The rung of the right colour moves below the thick rung of the left colour, on the uprights
`r + q`, `c + 1` after the upright that the thick rung fills. -/
noncomputable def thickDown (L : List ℕ) (r q c : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k (mergeWord (L ++ [r]) q 1) [] (swapUp k L (.split r q) [] (.split 1 c) R) *
    whisk k [] (splitWord (L ++ [r + q]) 1 c) (squareToI k L 1 r q (c :: R))

variable {k} (L : List ℕ) (p q r c e : ℕ) (R : List ℕ)

/-- The first crossing is a foam. -/
theorem thickUp_mem (hp : p + 1 ≤ n) (hr : r + 1 ≤ n) (he : r + e ≤ n) :
    thickUp k L p r e R ∈ foamCells k n (some (eraseZeros (L ++ [p, 1, r + e] ++ R)))
      (eRung L p r 1 ++ eRung (L ++ [p]) 1 e r)
      (eRung (L ++ [p + 1]) 0 e r ++ eRung L p 0 1) := by
  refine mul_mem_cells (y := mergeWord L p 1 ++ splitWord (L ++ [p, 1]) r e)
    (placed_mem _ _ (pieceCell_unzip_mem (L ++ [p]) 1 r (e :: R) (by omega))
      ((wordAct_splitWord' (L ++ [p, 1]) r e R (by simp)).trans (by simp))
      (by simp [eRung]) (by simp)) ?_
  have h := swapDown_mem (k := k) (n := n) (L := L) (u := .merge p 1) (M := [])
    (v := .split r e) (R := R) (by simp [Vertex.input]; omega) (by simp [Vertex.input]; omega)
  have e₀ : splitWord (L ++ [p + 1, 0]) r e = splitWord (L ++ [p + 1]) r e := by
    simp [splitWord, eraseZeros_cons]
  simpa [Vertex.word, Vertex.input, Vertex.output, eRung, mergeWord_eq_nil, splitWord_eq_nil, e₀]
    using h

/-- The second crossing is a foam. -/
theorem thickDown_mem (hc : c + 1 ≤ n) (hq : 1 + r + q ≤ n) :
    thickDown k L r q c R ∈ foamCells k n (some (eraseZeros (L ++ [r + q, c + 1] ++ R)))
      (eRung (L ++ [r]) q c 1 ++ splitWord L r q)
      (splitWord L r (1 + q) ++ eRung L (r + q) c 1) := by
  have h := swapUp_mem (k := k) (n := n) (L := L) (u := .split r q) (M := [])
    (v := .split 1 c) (R := R) (by simp [Vertex.input]; omega) (by simp [Vertex.input]; omega)
  simp only [Vertex.word, Vertex.input, Vertex.output, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, Nat.add_comm 1 c] at h
  refine mul_mem_cells
    (y := mergeWord (L ++ [r]) q 1 ++ (splitWord L r q ++ splitWord (L ++ [r + q]) 1 c))
    (whisk_mem _ _ h (by simp) (by simp [eRung]) (by simp)) ?_
  refine whisk_mem _ _ (squareToI_mem L 1 r q (c :: R) (by omega))
    ((wordAct_splitWord' (L ++ [r + q]) 1 c R (by simp [Nat.add_comm 1 c])).trans (by simp))
    (by simp [squareN]) (by simp [squareI, eRung])

end FoamCat
