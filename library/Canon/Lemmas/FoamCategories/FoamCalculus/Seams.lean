/-
The seam crossings are inverse isomorphisms.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Adjoint
import Canon.Lemmas.FoamCategories.FoamCalculus.Composites

/-!
# The seam crossings are inverse isomorphisms

A split is adjoint to the merge by the cup and the unzip, so the seam crossings of splits are
sent by mates to those of merges and the Matveev–Piergallini relations hold for both.

* `FoamCat.isWebAdjoint_split`, `FoamCat.isWebAdjoint_splitLeft`,
  `FoamCat.isWebAdjoint_splitRight`: the adjoint webs.
* `FoamCat.mergeAssoc_mul_mergeCoassoc`, `FoamCat.assoc_mul_coassoc` and their reverses.
* `FoamCat.interchange_gen_mem`, `FoamCat.interchange_mul_interchangeInv`: distant vertices.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

section

variable (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- A split is adjoint to the merge by the cup and the unzip. -/
theorem isWebAdjoint_split (h : a + b ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a + b] ++ R))) (some (eraseZeros (L ++ [a, b] ++ R)))
      (splitWord L a b) (mergeWord L a b) (pieceCell k L (.cup a b) R)
      (pieceCell k L (.unzip a b) R) where
  act_left := wordAct_splitWord L a b R
  act_right := wordAct_mergeWord L a b R h
  unit_mem := pieceCell_cup_mem L a b R h
  counit_mem := pieceCell_unzip_mem L a b R h
  zigzag_left := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells (y := splitWord L a b ++ mergeWord L a b ++
      splitWord L a b) (whisk_mem _ _ (pieceCell_cup_mem L a b R h) rfl (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_unzip_mem L a b R h) (wordAct_splitWord L a b R) (by simp)
        (by simp))) (one_mem_cells _ _)
    simp only [foamRel, Set.mem_union]
    exact .inl (.inl (.inl (.inl (.inr (.inr (.inl
      ⟨L, a, b, R, rfl, rfl, rfl, .inl rfl⟩))))))
  zigzag_right := by
    refine FoamEq.of_rel_sub ?_ (mul_mem_cells (y := mergeWord L a b ++ splitWord L a b ++
      mergeWord L a b) (whisk_mem _ _ (pieceCell_cup_mem L a b R h) (wordAct_mergeWord L a b R h)
      (by simp) (by simp))
      (whisk_mem _ _ (pieceCell_unzip_mem L a b R h) rfl (by simp) (by simp))) (one_mem_cells _ _)
    simp only [foamRel, Set.mem_union]
    exact .inl (.inl (.inl (.inl (.inr (.inl ⟨L, a, b, R, rfl, rfl, rfl, .inl rfl⟩)))))

/-- The nested unit of two splits, the left one last. -/
noncomputable def splitLeftUnit (k : Type u) [CommRing k] : FoamCell k :=
  pieceCell k L (.cup (a + b) c) R *
    whisk k (mergeWord L (a + b) c) (splitWord L (a + b) c) (pieceCell k L (.cup a b) (c :: R))

/-- The nested unit of two splits, the right one last. -/
noncomputable def splitRightUnit (k : Type u) [CommRing k] : FoamCell k :=
  pieceCell k L (.cup a (b + c)) R *
    whisk k (mergeWord L a (b + c)) (splitWord L a (b + c)) (pieceCell k (L ++ [a]) (.cup b c) R)

/-- The nested counit of two splits, the left one last. -/
noncomputable def splitLeftCounit (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (splitWord L a b) (mergeWord L a b) (pieceCell k L (.unzip (a + b) c) R) *
    pieceCell k L (.unzip a b) (c :: R)

/-- The nested counit of two splits, the right one last. -/
noncomputable def splitRightCounit (k : Type u) [CommRing k] : FoamCell k :=
  whisk k (splitWord (L ++ [a]) b c) (mergeWord (L ++ [a]) b c)
      (pieceCell k L (.unzip a (b + c)) R) *
    pieceCell k (L ++ [a]) (.unzip b c) R

/-- Two splits, the left one last, are adjoint to two merges. -/
theorem isWebAdjoint_splitLeft (h : a + b + c ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a + b + c] ++ R)))
      (some (eraseZeros (L ++ [a, b, c] ++ R))) (splitLeft L a b c) (mergeLeft L a b c)
      (splitLeftUnit L a b c R k) (splitLeftCounit L a b c R k) := by
  have h₂ := isWebAdjoint_split (k := k) L a b (c :: R) (n := n) (by omega)
  have h₁ := isWebAdjoint_split (k := k) L (a + b) c R h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
  exact h₁.comp h₂

/-- Two splits, the right one last, are adjoint to two merges. -/
theorem isWebAdjoint_splitRight (h : a + b + c ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a + b + c] ++ R)))
      (some (eraseZeros (L ++ [a, b, c] ++ R))) (splitRight L a b c) (mergeRight L a b c)
      (splitRightUnit L a b c R k) (splitRightCounit L a b c R k) := by
  rw [add_assoc]
  have h₂ := isWebAdjoint_split (k := k) (L ++ [a]) b c R (n := n) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₂
  have h₁ := isWebAdjoint_split (k := k) L a (b + c) R (n := n) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ ⊢
  exact h₁.comp h₂

/-- The seam crossing of merges is the mate of that of splits. -/
theorem mergeAssoc_eq_foamMate :
    mergeAssoc k L a b c R = foamMate (mergeLeft L a b c) (mergeRight L a b c)
      (splitLeftUnit L a b c R k) (splitRightCounit L a b c R k)
      (pieceCell k L (.assoc a b c) R) := by
  simp [mergeAssoc, foamMate, placed, splitLeftUnit, splitRightCounit, whisk_whisk, mul_assoc]

/-- The reverse seam crossing of merges is the mate of that of splits. -/
theorem mergeCoassoc_eq_foamMate :
    mergeCoassoc k L a b c R = foamMate (mergeRight L a b c) (mergeLeft L a b c)
      (splitRightUnit L a b c R k) (splitLeftCounit L a b c R k)
      (pieceCell k L (.coassoc a b c) R) := by
  simp [mergeCoassoc, foamMate, placed, splitRightUnit, splitLeftCounit, whisk_whisk, mul_assoc]

/-- The first Matveev–Piergallini relation, for merges. -/
theorem mergeAssoc_mul_mergeCoassoc (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (mergeRight L a b c) (mergeRight L a b c)
      (mergeAssoc k L a b c R * mergeCoassoc k L a b c R) 1 := by
  refine FoamEq.of_rel_sub ?_
    (mul_mem_cells (mergeAssoc_mem L a b c R h) (mergeCoassoc_mem L a b c R h)) (one_mem_cells _ _)
  simp only [foamRel, Set.mem_union]
  exact .inl (.inl (.inl (.inr ⟨L, a, b, c, R, rfl, .inl ⟨rfl, rfl, rfl⟩⟩)))

/-- The second Matveev–Piergallini relation, for merges. -/
theorem mergeCoassoc_mul_mergeAssoc (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (mergeLeft L a b c) (mergeLeft L a b c)
      (mergeCoassoc k L a b c R * mergeAssoc k L a b c R) 1 := by
  refine FoamEq.of_rel_sub ?_
    (mul_mem_cells (mergeCoassoc_mem L a b c R h) (mergeAssoc_mem L a b c R h)) (one_mem_cells _ _)
  simp only [foamRel, Set.mem_union]
  exact .inl (.inl (.inl (.inr ⟨L, a, b, c, R, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)))

/-- The first Matveev–Piergallini relation, for splits. -/
theorem assoc_mul_coassoc (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (splitLeft L a b c) (splitLeft L a b c)
      (pieceCell k L (.assoc a b c) R * pieceCell k L (.coassoc a b c) R) 1 := by
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_splitRight (k := k) L a b c R h
  have ha := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hc := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  refine foamMate_injective hl hl (mul_mem_cells ha hc) (one_mem_cells _ _) ?_
  refine (foamMate_mul hl hr hl ha hc).symm.trans ?_
  rw [← mergeAssoc_eq_foamMate, ← mergeCoassoc_eq_foamMate]
  exact (mergeCoassoc_mul_mergeAssoc L a b c R h).trans (foamMate_one hl).symm

/-- The second Matveev–Piergallini relation, for splits. -/
theorem coassoc_mul_assoc (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (splitRight L a b c)
      (splitRight L a b c)
      (pieceCell k L (.coassoc a b c) R * pieceCell k L (.assoc a b c) R) 1 := by
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_splitRight (k := k) L a b c R h
  have ha := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hc := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  refine foamMate_injective hr hr (mul_mem_cells hc ha) (one_mem_cells _ _) ?_
  refine (foamMate_mul hr hl hr hc ha).symm.trans ?_
  rw [← mergeAssoc_eq_foamMate, ← mergeCoassoc_eq_foamMate]
  exact (mergeAssoc_mul_mergeCoassoc L a b c R h).trans (foamMate_one hr).symm

end

section Interchange

/-- Moving a vertex moves its position. -/
theorem Vertex.shift_step (w : Vertex) (p q : ℕ) : (w.step p).shift q = w.step (q + p) := by
  cases w <;> rfl

/-- The exchange of two distant vertices takes the right one below the left one to the other
order, when the labels fit. -/
theorem interchange_gen_mem {u v : Vertex} (L M R : List ℕ)
    (hu : wordAct (webAct n) [u.step 0] (some u.input) = some u.output)
    (hv : wordAct (webAct n) [v.step 0] (some v.input) = some v.output) :
    FreeAlgebra.ι k ([], (⟨L, .interchange u M v, R⟩ : FoamGen), []) ∈
      foamCells k n (some (L ++ u.input ++ M ++ v.input ++ R))
        [u.step L.length, v.step (L ++ u.input ++ M).length]
        [v.step (L ++ u.output ++ M).length, u.step L.length] ∧
    FreeAlgebra.ι k ([], (⟨L, .interchangeInv u M v, R⟩ : FoamGen), []) ∈
      foamCells k n (some (L ++ u.input ++ M ++ v.input ++ R))
        [v.step (L ++ u.output ++ M).length, u.step L.length]
        [u.step L.length, v.step (L ++ u.input ++ M).length] := by
  have act : ∀ (w : Vertex) (A B : List ℕ),
      wordAct (webAct n) [w.step 0] (some w.input) = some w.output →
      webAct n (w.step A.length) (some (A ++ w.input ++ B)) = some (A ++ w.output ++ B) := by
    intro w A B hw
    simpa [Vertex.shift_step] using wordAct_map_shift hw A B
  have h₁ : wordAct (webAct n) [u.step L.length, v.step (L ++ u.input ++ M).length]
      (some (L ++ u.input ++ M ++ v.input ++ R)) = some (L ++ u.output ++ M ++ v.output ++ R) := by
    rw [wordAct_cons, wordAct_cons, wordAct_nil, act v (L ++ u.input ++ M) R hv]
    simpa using act u L (M ++ v.output ++ R) hu
  have h₂ : wordAct (webAct n) [v.step (L ++ u.output ++ M).length, u.step L.length]
      (some (L ++ u.input ++ M ++ v.input ++ R)) = some (L ++ u.output ++ M ++ v.output ++ R) := by
    rw [wordAct_cons, wordAct_cons, wordAct_nil]
    rw [show L ++ u.input ++ M ++ v.input ++ R = L ++ u.input ++ (M ++ v.input ++ R) by simp,
      act u L _ hu, show L ++ u.output ++ (M ++ v.input ++ R) =
        L ++ u.output ++ M ++ v.input ++ R by simp, act v _ R hv]
  constructor <;>
  · refine ι_mem_cells ⟨?_, ?_, ?_, ?_⟩
    · simp [FoamGen.reg, FoamPiece.source]
    · simp only [FoamGen.reg, FoamGen.dom, FoamGen.cod, FoamPiece.source, FoamPiece.bottom,
        FoamPiece.top, List.map_cons, List.map_nil, Vertex.shift_step, Nat.add_zero]
      simp only [List.length_append, List.append_assoc] at h₁ h₂ ⊢
      first | exact h₁.trans h₂.symm | exact h₂.trans h₁.symm
    · simp [FoamGen.dom, FoamPiece.bottom, Vertex.shift_step]
    · simp [FoamGen.cod, FoamPiece.top, Vertex.shift_step, isDiag_nil_iff]

/-- The two exchanges of distant vertices are inverse. -/
theorem interchange_mul_interchangeInv {u v : Vertex} (L M R : List ℕ)
    (hu : wordAct (webAct n) [u.step 0] (some u.input) = some u.output)
    (hv : wordAct (webAct n) [v.step 0] (some v.input) = some v.output) :
    FoamEq k n (some (L ++ u.input ++ M ++ v.input ++ R))
      [u.step L.length, v.step (L ++ u.input ++ M).length]
      [u.step L.length, v.step (L ++ u.input ++ M).length]
      (FreeAlgebra.ι k ([], (⟨L, .interchange u M v, R⟩ : FoamGen), []) *
        FreeAlgebra.ι k ([], (⟨L, .interchangeInv u M v, R⟩ : FoamGen), [])) 1 ∧
    FoamEq k n (some (L ++ u.input ++ M ++ v.input ++ R))
      [v.step (L ++ u.output ++ M).length, u.step L.length]
      [v.step (L ++ u.output ++ M).length, u.step L.length]
      (FreeAlgebra.ι k ([], (⟨L, .interchangeInv u M v, R⟩ : FoamGen), []) *
        FreeAlgebra.ι k ([], (⟨L, .interchange u M v, R⟩ : FoamGen), [])) 1 := by
  obtain ⟨hg, hg'⟩ := interchange_gen_mem (k := k) L M R hu hv
  constructor
  · refine FoamEq.of_rel_sub ?_ (mul_mem_cells hg hg') (one_mem_cells _ _)
    simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl
      ⟨L, u, M, v, R, ?_, .inl ⟨?_, ?_, rfl⟩⟩)))))))
    all_goals
      simp [FoamGen.reg, FoamGen.dom, FoamPiece.source, FoamPiece.bottom, Vertex.shift_step]
  · refine FoamEq.of_rel_sub ?_ (mul_mem_cells hg' hg) (one_mem_cells _ _)
    simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl
      ⟨L, u, M, v, R, ?_, .inr ⟨?_, ?_, rfl⟩⟩)))))))
    all_goals
      simp [FoamGen.reg, FoamGen.cod, FoamPiece.source, FoamPiece.top, Vertex.shift_step]

end Interchange

end FoamCat
