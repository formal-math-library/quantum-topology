import Canon.Lemmas.BorderedKnot.Duality.DD.CrossingRules
import Canon.Lemmas.BorderedKnot.Duality.DD.LocalDegrees
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis

/-!
# The Maslov grading in a window

`BorderedKnot.DDWindow.maslovOf` computes the Maslov grading of corners chosen at consecutive
crossings, from the directions of the strands in a window of the line above them.  Cut the crossings
of a marked sliced diagram into runs of consecutive rows, in any way: the official Maslov grading of
a Kauffman state is the sum of the values of `maslovOf` on the runs.

## Main definitions and results

* `Published3.Links.BorderedKnot.IsRun`: consecutive rows of a diagram show a word of crossings.
* `Published3.Links.BorderedKnot.sum_maslovTerm_eq_maslovOf`: the contribution of one run.
* `Published3.Links.BorderedKnot.stateMaslov_eq_sum_maslovOf`: the Maslov grading of a state.
-/

namespace Published3.Links.BorderedKnot

open _root_.BorderedKnot Diagram DDWindow Finset

variable (D : MarkedSlicedDiagram)

/-- The rows of the diagram `D` from the row `j` on show the crossings `st`, of which the last one
comes first, among the `w` strands behind the first `o` strands. -/
def IsRun (o w j : ℕ) : List Cross → Prop
  | [] => True
  | x :: st => IsRun o w j st ∧ (1 ≤ x.2 ∧ x.2 + 1 ≤ w) ∧
      pieceKind (Sliced.layer D.word (j + st.length)) = (if x.1 then .crossPos else .crossNeg) ∧
      pieceIndex (Sliced.layer D.word (j + st.length)) = o + x.2

/-- The corners that `q` chooses at the crossings in the `n` rows from the row `j` on, the last one
first. -/
def cornersOfRun (q : List Corner) (j : ℕ) : ℕ → List Corner
  | 0 => []
  | n + 1 => q.getD (D.crossIndex (j + n)) .north :: cornersOfRun q j n

/-- The Maslov contribution of a corner depends only on the directions of the two strands, so that
it may be read off in a window. -/
lemma maslov_window {o w c : ℕ} (hc : 1 ≤ c ∧ c + 1 ≤ w) (S : Finset ℕ) (q : Corner) :
    q.maslov ((range (w + 1)).filter fun t => genAt (upAt o w S) t) c = q.maslov S (o + c) := by
  have h : ∀ t, 1 ≤ t → t ≤ w →
      (t ∈ (range (w + 1)).filter (fun t => genAt (upAt o w S) t) ↔ o + t ∈ S) :=
    fun t h1 h2 => by simp [genAt_upAt h1 h2, show t < w + 1 by omega]
  simp only [Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign, h c hc.1 (by omega),
    h (c + 1) (by omega) hc.2, ← add_assoc]
  congr

variable {D}

/-- The row of a crossing. -/
lemma isCross_of_pieceKind {j : ℕ} {p : Bool}
    (h : pieceKind (Sliced.layer D.word j) = if p then .crossPos else .crossNeg) :
    j < D.word.length ∧ (StateSum.turnPiece (Sliced.layer D.word j)).isCross = true := by
  rw [pieceKind_eq_turnPiece] at h
  refine ⟨?_, by rw [h]; cases p <;> rfl⟩
  by_contra hj
  rw [Sliced.layer, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  cases p <;> simp [StateSum.turnPiece] at h

/-- The upward points below a run, seen in its window. -/
lemma upAt_run {o w j : ℕ} : ∀ {st : List Cross}, IsRun D o w j st →
    upAt o w (upwardPoints (D.dir.getD (j + st.length) [])) =
      upBelowAll w st (upAt o w (upwardPoints (D.dir.getD j [])))
  | [], _ => rfl
  | x :: st, h => by
    obtain ⟨h₁, hx, hk, hi⟩ := h
    obtain ⟨hj, hc⟩ := isCross_of_pieceKind hk
    obtain ⟨q, hs⟩ := D.isRowDiagram.shape hj
    have := image_swap_upwardPoints hs hc
    rw [pieceIndex_eq_turnAt] at hi
    rw [List.length_cons, ← add_assoc, ← this, hi, upAt_image_swap hx.1 hx.2, upAt_run h₁]
    rfl

/-- The crossings of a run contribute the value of `maslovOf` to the Maslov grading. -/
theorem sum_maslovTerm_eq_maslovOf {o w j : ℕ} (q : List Corner) : ∀ {st : List Cross},
    IsRun D o w j st →
    ∑ i ∈ range st.length,
        D.maslovTerm (D.crossIndex (j + i)) (q.getD (D.crossIndex (j + i)) .north) =
      maslovOf w (upAt o w (upwardPoints (D.dir.getD j []))) st (cornersOfRun D q j st.length)
  | [], _ => rfl
  | x :: st, h => by
    have hup := upAt_run h
    obtain ⟨h₁, hx, hk, hi⟩ := h
    obtain ⟨hj, hc⟩ := isCross_of_pieceKind hk
    have hrow := (D.getD_crossingRows_crossIndex hj hc).2
    rw [List.length_cons, sum_range_succ, sum_maslovTerm_eq_maslovOf q h₁, add_comm]
    refine congrArg (· + _) ?_
    rw [← hup, maslov_window hx, MarkedSlicedDiagram.maslovTerm, hrow, hk, hi]
    cases x.1 <;> simp [kindSign, add_assoc]

/-- **The Maslov grading of a state is the sum of the gradings in windows.**  The crossings of the
diagram `D` are cut into runs: the run `t` begins in the row `j t`, shows the crossings `st t` among
the `w t` strands behind the first `o t` ones, and every crossing lies in exactly one run. -/
theorem stateMaslov_eq_sum_maslovOf {ι : Type*} [Fintype ι] (o w j : ι → ℕ) (st : ι → List Cross)
    (hrun : ∀ t, IsRun D (o t) (w t) (j t) (st t))
    (hrow : ∀ i ∈ D.crossingRows, ∃! t, j t ≤ i ∧ i < j t + (st t).length) (q : List Corner) :
    D.stateMaslov q = ∑ t, maslovOf (w t) (upAt (o t) (w t) (upwardPoints (D.dir.getD (j t) [])))
      (st t) (cornersOfRun D q (j t) (st t).length) := by
  have hcross : ∀ t, ∀ i < (st t).length, j t + i < D.word.length ∧
      (StateSum.turnPiece (Sliced.layer D.word (j t + i))).isCross = true := by
    intro t
    have h := hrun t
    generalize st t = s at h
    induction s with
    | nil => simp
    | cons x s ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih h.1 i hi
      · exact isCross_of_pieceKind h.2.2.1
  have hmem : ∀ {i}, i < D.word.length →
      (StateSum.turnPiece (Sliced.layer D.word i)).isCross = true → i ∈ D.crossingRows :=
    fun h₁ h₂ => List.mem_filter.2 ⟨List.mem_range.2 h₁, by rwa [pieceKind_eq_turnPiece]⟩
  rw [D.stateMaslov_eq_sum]
  simp only [← sum_maslovTerm_eq_maslovOf q (hrun _)]
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ => D.crossIndex (j x.1 + x.2)) (fun x hx => ?_) (fun x hx y hy e => ?_)
    (fun k hk => ?_) fun x _ => rfl
  · obtain ⟨h₁, h₂⟩ := hcross x.1 x.2 (mem_range.1 (mem_sigma.1 hx).2)
    exact mem_range.2 (D.getD_crossingRows_crossIndex h₁ h₂).1
  · have hx' := mem_range.1 (mem_sigma.1 hx).2
    have hy' := mem_range.1 (mem_sigma.1 hy).2
    obtain ⟨h₁, h₂⟩ := hcross x.1 x.2 hx'
    obtain ⟨h₃, h₄⟩ := hcross y.1 y.2 hy'
    have e' := congrArg (D.crossingRows.getD · 0) e
    rw [(D.getD_crossingRows_crossIndex h₁ h₂).2, (D.getD_crossingRows_crossIndex h₃ h₄).2] at e'
    have ht := (hrow _ (hmem h₁ h₂)).unique ⟨Nat.le_add_right .., Nat.add_lt_add_left hx' _⟩
      (show j y.1 ≤ j x.1 + x.2 ∧ j x.1 + x.2 < j y.1 + (st y.1).length by omega)
    obtain ⟨t, a⟩ := x
    obtain ⟨t', b⟩ := y
    obtain rfl : t = t' := ht
    obtain rfl : a = b := by simpa using e'
    rfl
  · obtain ⟨h₁, h₂, h₃⟩ := D.crossingRows_getD (mem_range.1 hk)
    obtain ⟨t, ⟨h₄, h₅⟩, -⟩ := hrow _ (hmem h₁ h₂)
    refine ⟨⟨t, D.crossingRows.getD k 0 - j t⟩, mem_sigma.2 ⟨mem_univ t, mem_range.2 ?_⟩, ?_⟩
    · dsimp only
      omega
    · dsimp only
      rw [Nat.add_sub_cancel' h₄, h₃]

end Published3.Links.BorderedKnot
