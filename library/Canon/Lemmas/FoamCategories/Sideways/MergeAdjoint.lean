/-
Merges as left adjoints of splits, and closures of seam crossings.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Seams
import Canon.Lemmas.FoamCategories.Sideways.SquareMate

/-!
# Merges as left adjoints of splits

A merge is left adjoint to the split by the zip and the cap, and two merges to two splits by the
nested ones. The seam crossings of merges, closed by these caps, are the seam crossings of
splits closed by them.

* `FoamCat.isWebAdjoint_merge`, `FoamCat.isWebAdjoint_mergeLeft`,
  `FoamCat.isWebAdjoint_mergeRight`: the adjoint webs.
* `FoamCat.mergeAssoc_closed_caps`, `FoamCat.mergeCoassoc_closed_caps`: seam crossings move
  across closures.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- A merge is left adjoint to the split by the zip and the cap. -/
theorem isWebAdjoint_merge (h : a + b ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a, b] ++ R))) (some (eraseZeros (L ++ [a + b] ++ R)))
      (mergeWord L a b) (splitWord L a b) (pieceCell k L (.zip a b) R)
      (pieceCell k L (.cap a b) R) where
  act_left := wordAct_mergeWord L a b R h
  act_right := wordAct_splitWord L a b R
  unit_mem := pieceCell_zip_mem L a b R h
  counit_mem := pieceCell_cap_mem L a b R h
  zigzag_left := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells (y := mergeWord L a b ++ splitWord L a b ++
      mergeWord L a b) (whisk_mem _ _ (pieceCell_zip_mem L a b R h) rfl (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_cap_mem L a b R h) (wordAct_mergeWord L a b R h) (by simp)
        (by simp))) (one_mem_cells _ _)
    simp only [foamRel, Set.mem_union]
    exact .inl (.inl (.inl (.inl (.inr (.inl ⟨L, a, b, R, rfl, rfl, rfl, .inr rfl⟩)))))
  zigzag_right := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells (y := splitWord L a b ++ mergeWord L a b ++
      splitWord L a b) (whisk_mem _ _ (pieceCell_zip_mem L a b R h) (wordAct_splitWord L a b R)
      (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_cap_mem L a b R h) rfl (by simp) (by simp))) (one_mem_cells _ _)
    simp only [foamRel, Set.mem_union]
    exact .inl (.inl (.inl (.inl (.inr (.inr (.inl
      ⟨L, a, b, R, rfl, rfl, rfl, .inr rfl⟩))))))

/-- The nested unit of two merges, the left one first. -/
noncomputable def mergeLeftUnit (k : Type u) [CommRing k] : FoamCell k :=
  pieceCell k L (.zip a b) (c :: R) *
    whisk k (splitWord L a b) (mergeWord L a b) (pieceCell k L (.zip (a + b) c) R)

/-- The nested unit of two merges, the right one first. -/
noncomputable def mergeRightUnit (k : Type u) [CommRing k] : FoamCell k :=
  pieceCell k (L ++ [a]) (.zip b c) R *
    whisk k (splitWord (L ++ [a]) b c) (mergeWord (L ++ [a]) b c)
      (pieceCell k L (.zip a (b + c)) R)

/-- The nested counit of two merges, the left one first. -/
noncomputable def mergeLeftCounit (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeWord L (a + b) c) (splitWord L (a + b) c) (pieceCell k L (.cap a b) (c :: R)) *
    pieceCell k L (.cap (a + b) c) R

/-- The nested counit of two merges, the right one first. -/
noncomputable def mergeRightCounit (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (mergeWord L a (b + c)) (splitWord L a (b + c)) (pieceCell k (L ++ [a]) (.cap b c) R) *
    pieceCell k L (.cap a (b + c)) R

/-- Two merges, the left one first, are left adjoint to two splits. -/
theorem isWebAdjoint_mergeLeft (h : a + b + c ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (some (eraseZeros (L ++ [a + b + c] ++ R))) (mergeLeft L a b c) (splitLeft L a b c)
      (mergeLeftUnit L a b c R k) (mergeLeftCounit L a b c R k) := by
  have h₁ := isWebAdjoint_merge (k := k) L a b (c :: R) (n := n) (by omega)
  have h₂ := isWebAdjoint_merge (k := k) L (a + b) c R h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
  exact h₁.comp h₂

/-- Two merges, the right one first, are left adjoint to two splits. -/
theorem isWebAdjoint_mergeRight (h : a + b + c ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (some (eraseZeros (L ++ [a + b + c] ++ R))) (mergeRight L a b c) (splitRight L a b c)
      (mergeRightUnit L a b c R k) (mergeRightCounit L a b c R k) := by
  rw [add_assoc]
  have h₁ := isWebAdjoint_merge (k := k) (L ++ [a]) b c R (n := n) (by omega)
  have h₂ := isWebAdjoint_merge (k := k) L a (b + c) R (n := n) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
  exact h₁.comp h₂

/-- The seam crossing of merges is also the other mate of that of splits. -/
theorem mergeAssocAlt_eq :
    mergeAssocAlt k L a b c R = whisk k (mergeRight L a b c) [] (mergeLeftUnit L a b c R k) *
      whisk k (mergeRight L a b c) (mergeLeft L a b c) (pieceCell k L (.assoc a b c) R) *
      whisk k [] (mergeLeft L a b c) (mergeRightCounit L a b c R k) := by
  simp [mergeAssocAlt, placed, mergeLeftUnit, mergeRightCounit, whisk_whisk, mul_assoc]

/-- The reverse seam crossing of merges is also the other mate of that of splits. -/
theorem mergeCoassocAlt_eq :
    mergeCoassocAlt k L a b c R = whisk k (mergeLeft L a b c) [] (mergeRightUnit L a b c R k) *
      whisk k (mergeLeft L a b c) (mergeRight L a b c) (pieceCell k L (.coassoc a b c) R) *
      whisk k [] (mergeRight L a b c) (mergeLeftCounit L a b c R k) := by
  simp [mergeCoassocAlt, placed, mergeRightUnit, mergeLeftCounit, whisk_whisk, mul_assoc]

variable {L a b c R} (h : a + b + c ≤ n)

include h

/-- The two mates of a seam crossing of splits are equal. -/
theorem mergeAssocAlt_foamEq :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (mergeRight L a b c) (mergeLeft L a b c)
      (mergeAssocAlt k L a b c R) (mergeAssoc k L a b c R) := by
  have hl := isWebAdjoint_mergeLeft (k := k) L a b c R h
  have hr := isWebAdjoint_mergeRight (k := k) L a b c R h
  have halt : mergeAssocAlt k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (mergeRight L a b c) (mergeLeft L a b c) := by
    rw [mergeAssocAlt_eq]
    exact mul_mem_cells (y := mergeRight L a b c ++ splitRight L a b c ++ mergeLeft L a b c)
      (mul_mem_cells (y := mergeRight L a b c ++ splitLeft L a b c ++ mergeLeft L a b c)
        (whisk_mem _ _ hl.unit_mem rfl (by simp) (by simp))
        (whisk_mem _ _ (pieceCell_assoc_mem L a b c R) hl.act_left rfl rfl))
      (whisk_mem _ _ hr.counit_mem hl.act_left (by simp) (by simp))
  refine (FoamEq.of_rel_sub ?_ (mergeAssoc_mem L a b c R h) halt).symm
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inl (.inl (.inr ?_))))
  simp only [isotopyRel, Set.mem_ofPred_eq]
  refine .inr (.inr (.inr (.inr (.inr ?_))))
  exact ⟨L, a, b, c, R, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

/-- The two mates of a reverse seam crossing of splits are equal. -/
theorem mergeCoassocAlt_foamEq :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (mergeLeft L a b c) (mergeRight L a b c)
      (mergeCoassocAlt k L a b c R) (mergeCoassoc k L a b c R) := by
  have hl := isWebAdjoint_mergeLeft (k := k) L a b c R h
  have hr := isWebAdjoint_mergeRight (k := k) L a b c R h
  have halt : mergeCoassocAlt k L a b c R ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R)))
      (mergeLeft L a b c) (mergeRight L a b c) := by
    rw [mergeCoassocAlt_eq]
    exact mul_mem_cells (y := mergeLeft L a b c ++ splitLeft L a b c ++ mergeRight L a b c)
      (mul_mem_cells (y := mergeLeft L a b c ++ splitRight L a b c ++ mergeRight L a b c)
        (whisk_mem _ _ hr.unit_mem rfl (by simp) (by simp))
        (whisk_mem _ _ (pieceCell_coassoc_mem L a b c R) hr.act_left rfl rfl))
      (whisk_mem _ _ hl.counit_mem hr.act_left (by simp) (by simp))
  refine (FoamEq.of_rel_sub ?_ (mergeCoassoc_mem L a b c R h) halt).symm
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inl (.inl (.inr ?_))))
  simp only [isotopyRel, Set.mem_ofPred_eq]
  refine .inr (.inr (.inr (.inr (.inr ?_))))
  exact ⟨L, a, b, c, R, rfl, .inr ⟨rfl, rfl, rfl⟩⟩

/-- A seam crossing of merges closed by caps is that of splits closed by caps. -/
theorem mergeAssoc_closed_caps :
    IsSquareMate k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (mergeRight L a b c)
      (splitLeft L a b c) [] [] (mergeLeftCounit L a b c R k) (mergeRightCounit L a b c R k)
      (mergeAssoc k L a b c R) (pieceCell k L (.assoc a b c) R) := by
  have hl := isWebAdjoint_mergeLeft (k := k) L a b c R h
  have hr := isWebAdjoint_mergeRight (k := k) L a b c R h
  refine (isSquareMate_transpose hl hr rfl rfl (m := pieceCell k L (.assoc a b c) R)
    (by simpa using pieceCell_assoc_mem L a b c R)).congr hl ?_
  simpa [mergeAssocAlt_eq] using mergeAssocAlt_foamEq (k := k) (L := L) (R := R) h

/-- A reverse seam crossing of merges closed by caps is that of splits closed by caps. -/
theorem mergeCoassoc_closed_caps :
    IsSquareMate k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (mergeLeft L a b c)
      (splitRight L a b c) [] [] (mergeRightCounit L a b c R k) (mergeLeftCounit L a b c R k)
      (mergeCoassoc k L a b c R) (pieceCell k L (.coassoc a b c) R) := by
  have hl := isWebAdjoint_mergeLeft (k := k) L a b c R h
  have hr := isWebAdjoint_mergeRight (k := k) L a b c R h
  refine (isSquareMate_transpose hr hl rfl rfl (m := pieceCell k L (.coassoc a b c) R)
    (by simpa using pieceCell_coassoc_mem L a b c R)).congr hr ?_
  simpa [mergeCoassocAlt_eq] using mergeCoassocAlt_foamEq (k := k) (L := L) (R := R) h

end FoamCat
