/-
Dots moving along their facets.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence

/-!
# Dots move along their facets

* `FoamCat.pieceCell_congr`: a piece only sees its sheets with the zeros erased.
* `FoamCat.dot_past_mergeWord`, `FoamCat.dot_past_splitWord`: a dot passes a vertex on its left.
* `FoamCat.dot_past_splitWord_right`: a dot passes a split on its right.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A piece only sees the labels of its sheets that are not `0`. -/
theorem pieceCell_congr {L L' R R' : List ℕ} (π : FoamPiece) (hL : eraseZeros L = eraseZeros L')
    (hR : eraseZeros R = eraseZeros R') : pieceCell k L π R = pieceCell k L' π R' := by
  simp [pieceCell, hL, hR]

/-- A dot passes a vertex to its left. -/
theorem dot_slide_left (L : List ℕ) (w : Vertex) (M : List ℕ) (a : ℕ) (j : Fin a) (R : List ℕ)
    (hw : wordAct (webAct n) [w.step 0] (some w.input) = some w.output) :
    FoamEq k n (some (L ++ w.input ++ M ++ [a] ++ R)) [w.step L.length] [w.step L.length]
      (FreeAlgebra.ι k ([w.step L.length], (⟨L ++ w.input ++ M, .dot a j, R⟩ : FoamGen), []))
      (FreeAlgebra.ι k ([], (⟨L ++ w.output ++ M, .dot a j, R⟩ : FoamGen), [w.step L.length])) := by
  have hact : webAct n (w.step L.length) (some (L ++ w.input ++ (M ++ [a] ++ R))) =
      some (L ++ w.output ++ (M ++ [a] ++ R)) := by
    cases w <;> simpa [Vertex.step, WebStep.shift] using wordAct_map_shift hw L (M ++ [a] ++ R)
  refine FoamEq.of_rel_sub ?_ (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
    (ι_mem_cells ⟨?_, rfl, rfl, rfl⟩)
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inl
      ⟨L, w, M, .dot a j, R, rfl, rfl, rfl, ?_⟩))))))))
    simp [slideLeftVertex, FoamPiece.top, FoamPiece.bottom]
  · simp only [wordAct_cons, wordAct_nil, FoamGen.reg, FoamPiece.source]
    simpa using hact.symm

/-- A dot passes a vertex to its right. -/
theorem dot_slide_right (L : List ℕ) (a : ℕ) (j : Fin a) (M : List ℕ) (w : Vertex) (R : List ℕ)
    (hw : wordAct (webAct n) [w.step 0] (some w.input) = some w.output) :
    FoamEq k n (some (L ++ [a] ++ M ++ w.input ++ R)) [w.step (L ++ [a] ++ M).length]
      [w.step (L ++ [a] ++ M).length]
      (FreeAlgebra.ι k ([w.step (L ++ [a] ++ M).length],
        (⟨L, .dot a j, M ++ w.input ++ R⟩ : FoamGen), []))
      (FreeAlgebra.ι k ([], (⟨L, .dot a j, M ++ w.output ++ R⟩ : FoamGen),
        [w.step (L ++ [a] ++ M).length])) := by
  have hact : webAct n (w.step (L ++ [a] ++ M).length) (some (L ++ [a] ++ M ++ w.input ++ R)) =
      some (L ++ [a] ++ M ++ w.output ++ R) := by
    cases w <;> simpa [Vertex.step, WebStep.shift] using wordAct_map_shift hw (L ++ [a] ++ M) R
  refine FoamEq.of_rel_sub ?_ (ι_mem_cells ⟨?_, rfl, rfl, rfl⟩)
    (ι_mem_cells ⟨?_, rfl, rfl, rfl⟩)
  · simp only [foamRel, Set.mem_union]
    refine .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨L, .dot a j, M, w, R, ?_, ?_, ?_, ?_⟩)))))))))
    all_goals simp [slideRightVertex, FoamPiece.top, FoamPiece.bottom, FoamPiece.source,
      stateAfter, List.append_assoc, Nat.add_comm, Nat.add_left_comm]
  · simp [FoamGen.reg, FoamPiece.source]
  · simp only [wordAct_cons, wordAct_nil, FoamGen.reg, FoamPiece.source]
    simpa using hact.symm

section Words

variable (L : List ℕ) (a b : ℕ) (M : List ℕ) (c : ℕ) (j : Fin c) (R : List ℕ)

/-- A dot passes a merge to its left. -/
theorem dot_past_mergeWord (h : a + b ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b] ++ M ++ [c] ++ R))) (mergeWord L a b)
      (mergeWord L a b)
      (whisk k (mergeWord L a b) [] (pieceCell k (L ++ [a, b] ++ M) (.dot c j) R))
      (whisk k [] (mergeWord L a b) (pieceCell k (L ++ [a + b] ++ M) (.dot c j) R)) := by
  have hc : c ≠ 0 := by have := j.isLt; omega
  rw [mergeWord]
  split_ifs with h₀
  · rw [whisk_nil, whisk_nil]
    refine FoamEq.of_eq (pieceCell_congr _ ?_ rfl)
    rcases h₀ with rfl | rfl
    · simp
    · by_cases ha : a = 0 <;> simp [eraseZeros_cons, ha]
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    have key := dot_slide_left (k := k) (n := n) (eraseZeros L) (.merge a b) (eraseZeros M) c j
      (eraseZeros R) (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.mergeLabels, h, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb])
    simpa [pieceCell, FoamPiece.labels, whisk_ι, Vertex.step, Vertex.input, Vertex.output,
      eraseZeros_cons, ha, hb, hc, hc.symm, List.append_assoc] using key

/-- A dot passes a split to its left. -/
theorem dot_past_splitWord :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ M ++ [c] ++ R))) (splitWord L a b)
      (splitWord L a b)
      (whisk k (splitWord L a b) [] (pieceCell k (L ++ [a + b] ++ M) (.dot c j) R))
      (whisk k [] (splitWord L a b) (pieceCell k (L ++ [a, b] ++ M) (.dot c j) R)) := by
  have hc : c ≠ 0 := by have := j.isLt; omega
  rw [splitWord]
  split_ifs with h₀
  · rw [whisk_nil, whisk_nil]
    refine FoamEq.of_eq (pieceCell_congr _ ?_ rfl)
    rcases h₀ with rfl | rfl
    · simp
    · by_cases ha : a = 0 <;> simp [eraseZeros_cons, ha]
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    have key := dot_slide_left (k := k) (n := n) (eraseZeros L) (.split a b) (eraseZeros M) c j
      (eraseZeros R) (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.splitLabels, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb])
    simpa [pieceCell, FoamPiece.labels, whisk_ι, Vertex.step, Vertex.input, Vertex.output,
      eraseZeros_cons, ha, hb, hc, hc.symm, List.append_assoc] using key

/-- A dot passes a split to its right. -/
theorem dot_past_splitWord_right :
    FoamEq k n (some (eraseZeros (L ++ [c] ++ M ++ [a + b] ++ R)))
      (splitWord (L ++ [c] ++ M) a b) (splitWord (L ++ [c] ++ M) a b)
      (whisk k (splitWord (L ++ [c] ++ M) a b) [] (pieceCell k L (.dot c j) (M ++ [a + b] ++ R)))
      (whisk k [] (splitWord (L ++ [c] ++ M) a b)
        (pieceCell k L (.dot c j) (M ++ [a, b] ++ R))) := by
  have hc : c ≠ 0 := by have := j.isLt; omega
  rw [splitWord]
  split_ifs with h₀
  · rw [whisk_nil, whisk_nil]
    refine FoamEq.of_eq (pieceCell_congr _ rfl ?_)
    rcases h₀ with rfl | rfl
    · simp
    · by_cases ha : a = 0 <;> simp [eraseZeros_cons, ha]
  · obtain ⟨ha, hb⟩ := not_or.1 h₀
    have key := dot_slide_right (k := k) (n := n) (eraseZeros L) c j (eraseZeros M) (.split a b)
      (eraseZeros R) (by simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
        WebStep.splitLabels, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb])
    simpa [pieceCell, FoamPiece.labels, whisk_ι, Vertex.step, Vertex.input, Vertex.output,
      eraseZeros_cons, ha, hb, hc, hc.symm, List.append_assoc] using key

end Words

end FoamCat
