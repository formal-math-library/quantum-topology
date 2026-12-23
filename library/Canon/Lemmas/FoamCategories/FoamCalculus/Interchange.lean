/-
Exchanges of heights of two vertices.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Seams
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces

/-!
# Exchanges of heights with the zeros erased

* `FoamCat.swapDown`, `FoamCat.swapUp`: a vertex passes one to its right downwards or upwards.
* `FoamCat.swapDown_mem`, `FoamCat.swapUp_mem`, `FoamCat.swapDown_mul_swapUp`,
  `FoamCat.swapUp_mul_swapDown`: they are mutually inverse foams.
-/

universe u

open PresentedBicategory

namespace FoamCat

/-- The word of a merge beside the labels `L`. -/
@[simp]
theorem Vertex.word_merge (a b : ℕ) (L : List ℕ) : (merge a b).word L = mergeWord L a b := rfl

/-- The word of a split beside the labels `L`. -/
@[simp]
theorem Vertex.word_split (a b : ℕ) (L : List ℕ) : (split a b).word L = splitWord L a b := rfl

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A vertex with labels at most `n` acts as its labels say. -/
theorem Vertex.wordAct_word (w : Vertex) (L R : List ℕ) (h : w.input.sum ≤ n) :
    wordAct (webAct n) (w.word L) (some (eraseZeros (L ++ w.input ++ R))) =
      some (eraseZeros (L ++ w.output ++ R)) := by
  cases w with
  | merge a b => exact wordAct_mergeWord L a b R (by simpa [Vertex.input] using h)
  | split a b => exact wordAct_splitWord L a b R

/-- A vertex only sees its position. -/
theorem Vertex.word_congr (w : Vertex) {L L' : List ℕ} (h : eraseZeros L = eraseZeros L') :
    w.word L = w.word L' := by
  cases w <;> simp [mergeWord, splitWord, h]

/-- An erased vertex is no vertex and keeps the labels. -/
theorem Vertex.word_of_zero (w : Vertex) (h : 0 ∈ w.labels) (L : List ℕ) :
    w.word L = [] ∧ eraseZeros w.input = eraseZeros w.output := by
  cases w <;>
    rename_i a b <;>
      rcases (by simpa [Vertex.labels, eq_comm] using h : a = 0 ∨ b = 0) with rfl | rfl <;>
        simp [mergeWord, splitWord, Vertex.input, Vertex.output, eraseZeros, List.filter_cons]

/-- The vertex `u` passes `v`, which stands to its right, from above to below. -/
noncomputable def swapDown (k : Type u) [CommRing k] (L : List ℕ) (u : Vertex) (M : List ℕ)
    (v : Vertex) (R : List ℕ) : FoamCell k :=
  pieceCell k L (.interchange u (eraseZeros M) v) R

/-- The vertex `u` passes `v`, which stands to its right, from below to above. -/
noncomputable def swapUp (k : Type u) [CommRing k] (L : List ℕ) (u : Vertex) (M : List ℕ)
    (v : Vertex) (R : List ℕ) : FoamCell k :=
  pieceCell k L (.interchangeInv u (eraseZeros M) v) R

variable (L : List ℕ) (u : Vertex) (M : List ℕ) (v : Vertex) (R : List ℕ)

/-- An exchange with an erased vertex is trivial. -/
theorem swap_eq_one (h : 0 ∈ u.labels ++ v.labels) :
    swapDown k L u M v R = 1 ∧ swapUp k L u M v R = 1 :=
  ⟨pieceCell_eq_one L R (by simpa [FoamPiece.labels] using h),
    pieceCell_eq_one L R (by simpa [FoamPiece.labels] using h)⟩

/-- The two webs of an exchange with an erased vertex agree. -/
theorem word_append_word_of_zero (h : 0 ∈ u.labels ++ v.labels) :
    u.word L ++ v.word (L ++ u.input ++ M) = v.word (L ++ u.output ++ M) ++ u.word L := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨hw, he⟩ := u.word_of_zero h L
    simp only [hw, List.nil_append, List.append_nil]
    exact v.word_congr (by simp [he])
  · simp [(v.word_of_zero h _).1]

/-- An exchange is a foam. -/
theorem swapDown_mem (hu : u.input.sum ≤ n) (hv : v.input.sum ≤ n) :
    swapDown k L u M v R ∈ foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
      (u.word L ++ v.word (L ++ u.input ++ M)) (v.word (L ++ u.output ++ M) ++ u.word L) := by
  by_cases h₀ : 0 ∈ u.labels ++ v.labels
  · rw [(swap_eq_one L u M v R h₀).1, word_append_word_of_zero L u M v h₀]
    exact one_mem_cells _ _
  · have key := (interchange_gen_mem (k := k) (n := n) (u := u) (v := v) (eraseZeros L)
      (eraseZeros M) (eraseZeros R) (hu := ?_) (hv := ?_)).1
    · cases u <;> cases v <;>
        simp_all [swapDown, pieceCell, FoamPiece.labels, Vertex.labels, Vertex.step, Vertex.input,
          Vertex.output, mergeWord, splitWord, eraseZeros_cons, eq_comm, List.append_assoc]
    · cases u <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]
    · cases v <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]

/-- A reverse exchange is a foam. -/
theorem swapUp_mem (hu : u.input.sum ≤ n) (hv : v.input.sum ≤ n) :
    swapUp k L u M v R ∈ foamCells k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
      (v.word (L ++ u.output ++ M) ++ u.word L) (u.word L ++ v.word (L ++ u.input ++ M)) := by
  by_cases h₀ : 0 ∈ u.labels ++ v.labels
  · rw [(swap_eq_one L u M v R h₀).2, word_append_word_of_zero L u M v h₀]
    exact one_mem_cells _ _
  · have key := (interchange_gen_mem (k := k) (n := n) (u := u) (v := v) (eraseZeros L)
      (eraseZeros M) (eraseZeros R) (hu := ?_) (hv := ?_)).2
    · cases u <;> cases v <;>
        simp_all [swapUp, pieceCell, FoamPiece.labels, Vertex.labels, Vertex.step, Vertex.input,
          Vertex.output, mergeWord, splitWord, eraseZeros_cons, eq_comm, List.append_assoc]
    · cases u <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]
    · cases v <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]

/-- The two exchanges are inverse. -/
theorem swapDown_mul_swapUp (hu : u.input.sum ≤ n) (hv : v.input.sum ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
      (u.word L ++ v.word (L ++ u.input ++ M)) (u.word L ++ v.word (L ++ u.input ++ M))
      (swapDown k L u M v R * swapUp k L u M v R) 1 := by
  by_cases h₀ : 0 ∈ u.labels ++ v.labels
  · rw [(swap_eq_one L u M v R h₀).1, (swap_eq_one L u M v R h₀).2, mul_one]
  · have key := (interchange_mul_interchangeInv (k := k) (n := n) (u := u) (v := v)
      (eraseZeros L) (eraseZeros M) (eraseZeros R) (hu := ?_) (hv := ?_)).1
    · cases u <;> cases v <;>
        simp_all [swapDown, swapUp, pieceCell, FoamPiece.labels, Vertex.labels, Vertex.step,
          Vertex.input, mergeWord, splitWord, eraseZeros_cons, eq_comm, List.append_assoc]
    · cases u <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]
    · cases v <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]

/-- The two exchanges are inverse, in the other order. -/
theorem swapUp_mul_swapDown (hu : u.input.sum ≤ n) (hv : v.input.sum ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ u.input ++ M ++ v.input ++ R)))
      (v.word (L ++ u.output ++ M) ++ u.word L) (v.word (L ++ u.output ++ M) ++ u.word L)
      (swapUp k L u M v R * swapDown k L u M v R) 1 := by
  by_cases h₀ : 0 ∈ u.labels ++ v.labels
  · rw [(swap_eq_one L u M v R h₀).1, (swap_eq_one L u M v R h₀).2, mul_one]
  · have key := (interchange_mul_interchangeInv (k := k) (n := n) (u := u) (v := v)
      (eraseZeros L) (eraseZeros M) (eraseZeros R) (hu := ?_) (hv := ?_)).2
    · cases u <;> cases v <;>
        simp_all [swapDown, swapUp, pieceCell, FoamPiece.labels, Vertex.labels, Vertex.step,
          Vertex.input, Vertex.output, mergeWord, splitWord, eraseZeros_cons, eq_comm,
          List.append_assoc]
    · cases u <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]
    · cases v <;>
        simp_all [Vertex.labels, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
          WebStep.mergeLabels, WebStep.splitLabels, eq_comm, Nat.pos_iff_ne_zero]

end FoamCat
