/-
Quarter turns of the crossing of two seams.
-/
import Canon.Lemmas.FoamCategories.Sideways.SquareMoves
import Canon.Lemmas.FoamCategories.SpaceFoam.SquareTurn

/-!
# Quarter turns of the crossing of two seams

Where two seams cross, three facets meet four others in a point. Read from the left, the crossing is
one of six foams between webs, according to the sides on which the seams open: a seam crossing of
splits or of merges, or a foam between a split followed by a merge and a merge followed by a split.
Turned by a quarter, each of them is the next.

* `FoamCat.crossingUp`, `FoamCat.crossingDown`: the two crossings that are not yet in
  `Canon.FoamCategories.Foam.Relations`.
* `FoamCat.isSquareMate_assoc` and the theorems after it: the quarter turns.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] {n : ℕ} (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The crossing of two seams, seen from the facets `a`, `b + c`, that leads through the facet
`a + b + c` below and the facets `a`, `b`, `c` above. -/
noncomputable def crossingUp : FoamCell k :=
  placed k [] L (.cup a b) (c :: R) (splitWord L (a + b) c ++ mergeWord L a (b + c)) *
    placed k (mergeWord L a b) L (.assoc a b c) R (mergeWord L a (b + c)) *
    placed k (mergeWord L a b ++ splitWord (L ++ [a]) b c) L (.unzip a (b + c)) R []

/-- The crossing of two seams, seen from the facets `a`, `b + c`, that leads through the facets
`a`, `b`, `c` below and the facet `a + b + c` above. -/
noncomputable def crossingDown : FoamCell k :=
  placed k (mergeWord L a b ++ splitWord (L ++ [a]) b c) L (.zip a (b + c)) R [] *
    placed k (mergeWord L a b) L (.coassoc a b c) R (mergeWord L a (b + c)) *
    placed k [] L (.cap a b) (c :: R) (splitWord L (a + b) c ++ mergeWord L a (b + c))

variable {k} {L a b c R} (h : a + b + c ≤ n)

include h

/-- A quarter turn of the seam crossing of splits. -/
theorem isSquareMate_assoc :
    IsSquareMate k n (some (eraseZeros (L ++ [a, b + c] ++ R))) (splitWord L a b)
      (mergeWord L a (b + c)) (splitWord L (a + b) c) (splitWord (L ++ [a]) b c)
      (pieceCell k L (.unzip a (b + c)) R) (pieceCell k L (.unzip a b) (c :: R))
      (pieceCell k L (.assoc a b c) R) (crossingUp k L a b c R) := by
  have h₁ := isWebAdjoint_split (k := k) (n := n) L a (b + c) R (by omega)
  have h₂ := isWebAdjoint_split (k := k) (n := n) L a b (c :: R) (by omega)
  have hA := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hg := wordAct_splitWord (n := n) L (a + b) c R
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    add_assoc] at h₁ h₂ hA hg ⊢
  have := isSquareMate_untranspose h₁ h₂ hg hA
  simpa [crossingUp, placed, List.append_assoc] using this

/-- A quarter turn that leads to the reverse seam crossing of splits. -/
theorem isSquareMate_coassoc :
    IsSquareMate k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (mergeWord L a b)
      (splitWord L a (b + c)) (splitWord (L ++ [a]) b c) (splitWord L (a + b) c)
      (pieceCell k L (.cap a (b + c)) R) (pieceCell k L (.cap a b) (c :: R))
      (crossingDown k L a b c R) (pieceCell k L (.coassoc a b c) R) := by
  have h₁ := isWebAdjoint_merge (k := k) (n := n) L a (b + c) R (by omega)
  have h₂ := isWebAdjoint_merge (k := k) (n := n) L a b (c :: R) (by omega)
  have hA := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  have hg := wordAct_splitWord (n := n) (L ++ [a]) b c R
  have hh := wordAct_splitWord (n := n) L (a + b) c R
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    add_assoc] at h₁ h₂ hA hg hh ⊢
  have := isSquareMate_transpose h₁ h₂ hg hh hA
  simpa [crossingDown, placed, List.append_assoc] using this

/-- A quarter turn between a square and the seam crossing of merges. -/
theorem isSquareMate_squareToI_mergeAssoc :
    IsSquareMate k n (some (eraseZeros (L ++ [a + b, c] ++ R))) (mergeWord L a (b + c))
      (splitWord L a b) (mergeWord (L ++ [a]) b c) (mergeWord L (a + b) c)
      (pieceCell k L (.cap a b) (c :: R)) (pieceCell k L (.cap a (b + c)) R)
      (mergeAssoc k L a b c R) (squareToI k L c a b R) := by
  have hA := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hI := squareToI_mem (k := k) (n := n) L c a b R (by omega)
  have hM := mergeAssoc_mem (k := k) (n := n) L a b c R h
  have T := isSquareMate_squareToI (k := k) (n := n) (L := L) (a := c) (c := a) (e := b) (R := R)
    (by omega)
  have D := mergeAssoc_closed_caps (k := k) (n := n) (L := L) (a := a) (b := b) (c := c) (R := R) h
  have hl₀ := isWebAdjoint_merge (k := k) (n := n) L (a + b) c R (by omega)
  have hl₁ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a]) b c R (by omega)
  have hk₀ := isWebAdjoint_merge (k := k) (n := n) L a (b + c) R (by omega)
  have hk₁ := isWebAdjoint_merge (k := k) (n := n) L a b (c :: R) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    mergeLeft, mergeRight, squareI, squareN, mergeLeftCounit, mergeRightCounit, add_assoc,
    Nat.add_comm c b] at hA hI hM T D hl₀ hl₁ hk₀ hk₁ ⊢
  exact T.of_double hl₀ hl₁ hk₁ hk₀ hI hM D

omit h in
/-- The crossing of two seams goes from the one web to the other. -/
theorem crossingUp_mem (h : a + b + c ≤ n) :
    crossingUp k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + c] ++ R)))
      (splitWord L (a + b) c ++ mergeWord L a (b + c))
      (mergeWord L a b ++ splitWord (L ++ [a]) b c) := by
  have hm := wordAct_mergeWord (n := n) L a (b + c) R (by omega)
  have hs := wordAct_splitWord (n := n) L (a + b) c R
  have hs' := wordAct_splitWord (n := n) (L ++ [a]) b c R
  have hm' := wordAct_mergeWord (n := n) L a b (c :: R) (by omega)
  have h₁ := pieceCell_cup_mem (k := k) (n := n) L a b (c :: R) (by omega)
  have h₂ := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have h₃ := pieceCell_unzip_mem (k := k) (n := n) L a (b + c) R (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    add_assoc] at hm hs hs' hm' h₁ h₂ h₃ ⊢
  refine mul_mem_cells (y := mergeWord L a b ++ splitWord (L ++ [a]) b c ++
    (splitWord L a (b + c) ++ mergeWord L a (b + c))) (mul_mem_cells (y := mergeWord L a b ++
      (splitWord L a b ++ splitWord L (a + b) c) ++ mergeWord L a (b + c)) ?_ ?_) ?_
  · exact placed_mem _ _ h₁ (wordAct_append_of_eq hm hs) (by simp) (by simp)
  · exact placed_mem _ _ h₂ hm (by simp) (by simp)
  · exact placed_mem _ _ h₃ rfl (by simp) (by simp)

omit h in
/-- The crossing of two seams goes from the one web to the other. -/
theorem crossingDown_mem (h : a + b + c ≤ n) :
    crossingDown k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b + c] ++ R)))
      (mergeWord L a b ++ splitWord (L ++ [a]) b c)
      (splitWord L (a + b) c ++ mergeWord L a (b + c)) := by
  have hm := wordAct_mergeWord (n := n) L a (b + c) R (by omega)
  have hs := wordAct_splitWord (n := n) L (a + b) c R
  have hs' := wordAct_splitWord (n := n) (L ++ [a]) b c R
  have hm' := wordAct_mergeWord (n := n) L a b (c :: R) (by omega)
  have h₁ := pieceCell_cap_mem (k := k) (n := n) L a b (c :: R) (by omega)
  have h₂ := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  have h₃ := pieceCell_zip_mem (k := k) (n := n) L a (b + c) R (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    add_assoc] at hm hs hs' hm' h₁ h₂ h₃ ⊢
  refine mul_mem_cells (y := mergeWord L a b ++
      (splitWord L a b ++ splitWord L (a + b) c) ++ mergeWord L a (b + c)) (mul_mem_cells
    (y := mergeWord L a b ++ splitWord (L ++ [a]) b c ++
    (splitWord L a (b + c) ++ mergeWord L a (b + c))) ?_ ?_) ?_
  · exact placed_mem _ _ h₃ rfl (by simp) (by simp)
  · exact placed_mem _ _ h₂ hm (by simp) (by simp)
  · exact placed_mem _ _ h₁ (wordAct_append_of_eq hm hs) (by simp) (by simp)

/-- A quarter turn of the seam crossing of merges. -/
theorem isSquareMate_mergeAssoc_crossingUp :
    IsSquareMate k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (splitWord L (a + b) c)
      (mergeWord (L ++ [a]) b c) (mergeWord L a (b + c)) (mergeWord L a b)
      (pieceCell k (L ++ [a]) (.unzip b c) R) (pieceCell k L (.unzip (a + b) c) R)
      (crossingUp k L a b c R) (mergeAssoc k L a b c R) := by
  have hA := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hU := crossingUp_mem (k := k) (L := L) (R := R) h
  have hM := mergeAssoc_mem (k := k) (n := n) L a b c R h
  have T := isSquareMate_assoc (k := k) (L := L) (R := R) h
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_splitRight (k := k) L a b c R h
  have D := isSquareMate_untranspose hr hl (g := []) (h := []) rfl (by simpa using hA)
  have hl₀ := isWebAdjoint_split (k := k) (n := n) L (a + b) c R (by omega)
  have hl₁ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) b c R (by omega)
  have hk₀ := isWebAdjoint_split (k := k) (n := n) L a (b + c) R (by omega)
  have hk₁ := isWebAdjoint_split (k := k) (n := n) L a b (c :: R) (by omega)
  have e := mergeAssoc_eq_foamMate (k := k) L a b c R
  rw [foamMate] at e
  simp only [List.nil_append, List.append_nil, ← e] at D
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    mergeLeft, mergeRight, splitLeftCounit, splitRightCounit, add_assoc]
    at hA hU hM T D hl₀ hl₁ hk₀ hk₁ ⊢
  exact T.of_double_right hl₁ hl₀ hk₀ hk₁ hU hM D

/-- A quarter turn of the reverse seam crossing of merges. -/
theorem isSquareMate_crossingDown_mergeCoassoc :
    IsSquareMate k n (some (eraseZeros (L ++ [a, b + c] ++ R))) (mergeWord L (a + b) c)
      (splitWord (L ++ [a]) b c) (mergeWord L a b) (mergeWord L a (b + c))
      (pieceCell k (L ++ [a]) (.cap b c) R) (pieceCell k L (.cap (a + b) c) R)
      (mergeCoassoc k L a b c R) (crossingDown k L a b c R) := by
  have hA := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  have hI := crossingDown_mem (k := k) (L := L) (R := R) h
  have hM := mergeCoassoc_mem (k := k) (n := n) L a b c R h
  have T := isSquareMate_coassoc (k := k) (L := L) (R := R) h
  have D := mergeCoassoc_closed_caps (k := k) (n := n) (L := L) (a := a) (b := b) (c := c)
    (R := R) h
  have hl₀ := isWebAdjoint_merge (k := k) (n := n) L (a + b) c R (by omega)
  have hl₁ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a]) b c R (by omega)
  have hk₀ := isWebAdjoint_merge (k := k) (n := n) L a (b + c) R (by omega)
  have hk₁ := isWebAdjoint_merge (k := k) (n := n) L a b (c :: R) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    mergeLeft, mergeRight, mergeLeftCounit, mergeRightCounit, add_assoc]
    at hA hI hM T D hl₀ hl₁ hk₀ hk₁ ⊢
  exact T.of_double hk₀ hk₁ hl₁ hl₀ hI hM D

/-- A quarter turn between a square and the reverse seam crossing of splits. -/
theorem isSquareMate_squareToN_coassoc :
    IsSquareMate k n (some (eraseZeros (L ++ [a + b, c] ++ R))) (splitWord (L ++ [a]) b c)
      (mergeWord L (a + b) c) (splitWord L a (b + c)) (splitWord L a b)
      (pieceCell k L (.unzip (a + b) c) R) (pieceCell k (L ++ [a]) (.unzip b c) R)
      (pieceCell k L (.coassoc a b c) R) (squareToN k L c a b R) := by
  have hA := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  have hI := squareToN_mem (k := k) (n := n) L c a b R (by omega)
  have hM := mergeCoassoc_mem (k := k) (n := n) L a b c R h
  have T := isSquareMate_squareToN (k := k) (n := n) (L := L) (a := c) (c := a) (e := b) (R := R)
    (by omega)
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_splitRight (k := k) L a b c R h
  have D := isSquareMate_untranspose hl hr (g := []) (h := []) rfl (by simpa using hA)
  have hl₀ := isWebAdjoint_split (k := k) (n := n) L (a + b) c R (by omega)
  have hl₁ := isWebAdjoint_split (k := k) (n := n) (L ++ [a]) b c R (by omega)
  have hk₀ := isWebAdjoint_split (k := k) (n := n) L a (b + c) R (by omega)
  have hk₁ := isWebAdjoint_split (k := k) (n := n) L a b (c :: R) (by omega)
  have e := mergeCoassoc_eq_foamMate (k := k) L a b c R
  rw [foamMate] at e
  simp only [List.nil_append, List.append_nil, ← e] at D
  simp only [List.append_assoc, List.cons_append, List.nil_append, splitLeft, splitRight,
    mergeLeft, mergeRight, squareI, squareN, splitLeftCounit, splitRightCounit, add_assoc,
    Nat.add_comm c b] at hA hI hM T D hl₀ hl₁ hk₀ hk₁ ⊢
  exact T.of_double hk₁ hk₀ hl₀ hl₁ hI hA D

end FoamCat
