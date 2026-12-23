/-
The Alexander functions of a state of a grid diagram and of the state of its stabilization.
-/
import Canon.Lemmas.Grid.StabilizationMaslov
import Canon.Lemmas.Grid.StabilizationComponent
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.AlexanderIntegral

/-!
# Stabilization: the Alexander functions of the states

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), and let a grid
state of `G` become a grid state of `G'` by inserting the new lattice point
(`Grid.insertPoint`).  The Alexander function of the new state, for the component of an old
column, is that of the old state in the second pattern of the block; in the first pattern it is
one less for the component of the `O` of the split row and the same for the other components.

No count is needed beyond the one for the Maslov function.  Four times the Alexander function of
a set `s` of columns is a combination of four sums `Grid.maslovSum`, for the `O`s, for the `X`s,
and for the two placements of decorations that take the `O`s on `s` and the `X`s off `s`,
respectively the `X`s on `s` and the `O`s off `s` (`Grid.alexanderNum_eq_maslovSum`), and each of
the four sums changes under the insertion as the Maslov function does
(`Grid.maslovSum_insertPoint`).
-/

namespace Grid

open Equiv

variable {n : ℕ}

/-- A sum over a finite set of columns as a sum over all columns. -/
private theorem sum_mem_eq (s : Finset (Fin n)) (F : Fin n → ℤ) :
    ∑ i ∈ s, F i = ∑ i, if i ∈ s then F i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- A condition on a sum is a condition on its terms. -/
private theorem ite_sum_zero (P : Prop) [Decidable P] (F : Fin n → ℤ) :
    (if P then ∑ j, F j else 0) = ∑ j, if P then F j else 0 := by
  split_ifs
  · rfl
  · rw [Finset.sum_const_zero]

/-- Four times the Alexander function of a set `s` of columns, through the sums
`Grid.maslovSum` of four placements of decorations: the `O`s, the `X`s, the `O`s on `s` with the
`X`s off `s`, and the `X`s on `s` with the `O`s off `s`. -/
theorem alexanderNum_eq_maslovSum (O X x : Perm (Fin n)) (s : Finset (Fin n)) :
    alexanderNum O X x s =
      maslovSum O x - maslovSum X x + maslovSum (s.piecewise (⇑O) (⇑X)) x
        - maslovSum (s.piecewise (⇑X) (⇑O)) x - 2 * ((s.card : ℤ) - 1) := by
  unfold alexanderNum symPairCount maslovSum
  rw [pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
    pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
    pairCount_markPoints_markPoints, pairCount_markPoints_markPoints,
    pairCount_markPoints_markPoints, pairCount_markPoints_markPoints,
    pairCount_markPoints_markPoints, pairCount_markPoints_markPoints,
    pairCount_markPoints_markPoints, pairCount_markPoints_markPoints]
  simp only [sum_mem_eq s, ite_sum_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp only [hi, hj, Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem, if_true,
      if_false, not_false_eq_true] <;> ring

namespace Diagram

variable {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- The row to which a decoration off the split row goes does not depend on the row chosen for
the decoration of the split row. -/
private theorem splitRow_of_ne {j r : Fin n} (hr : r ≠ j) (t t' : Fin (n + 1)) :
    splitRow j t r = splitRow j t' r := by
  unfold splitRow
  rw [if_neg hr, if_neg hr]

/-- **Four times the Alexander function of a state with the new point inserted.**  For the
component of an old column it differs from that of the old state only if the `O` of the split row
lies on the component, and then by two, plus twice the difference of the two indicators "the new
`O`, respectively the new `X`, is the upper right or the lower left square at the new point". -/
theorem StabX.alexanderNum_insertPoint (h : G.StabX G' j p rO rX) (x : Perm (Fin n))
    (i : Fin n) :
    alexanderNum G'.O G'.X (insertPoint (G.X.symm j).succ j.succ x)
        (G'.columns (G'.comp (p.succAbove i))) =
      alexanderNum G.O G.X x (G.columns (G.comp i)) -
        if G.O.symm j ∈ G.columns (G.comp i) then
          2 * (if (p = (G.X.symm j).succ ∧ rX = j.succ) ∨
              (p = (G.X.symm j).castSucc ∧ rX = j.castSucc) then (1 : ℤ) else 0) -
            2 * (if (p = (G.X.symm j).succ ∧ rO = j.succ) ∨
              (p = (G.X.symm j).castSucc ∧ rO = j.castSucc) then (1 : ℤ) else 0) + 2
        else 0 := by
  have hrows : (rX = j.castSucc ∧ rO = j.succ) ∨ (rX = j.succ ∧ rO = j.castSucc) :=
    h.rows.elim (fun h' => Or.inr ⟨h'.2, h'.1⟩) fun h' => Or.inl ⟨h'.2, h'.1⟩
  have hcard : ((G'.columns (G'.comp (p.succAbove i))).card : ℤ) =
      (G.columns (G.comp i)).card + if G.O.symm j ∈ G.columns (G.comp i) then 1 else 0 := by
    have h1 := h.numO_comp_succAbove i
    unfold numO at h1
    rw [h1]
    push_cast
    split_ifs <;> rfl
  have hcq : G.X.symm j ∈ G.columns (G.comp i) ↔ G.O.symm j ∈ G.columns (G.comp i) := by
    rw [mem_columns, mem_columns, comp_X_symm]
  have hO : ∀ i', G.O i' = j → i' = G.O.symm j := fun i' hi' => by
    rw [← hi', Equiv.symm_apply_apply]
  have hX : ∀ i', G.X i' = j → i' = G.X.symm j := fun i' hi' => by
    rw [← hi', Equiv.symm_apply_apply]
  have hmem : ∀ i', p.succAbove i' ∈ G'.columns (G'.comp (p.succAbove i)) ↔
      i' ∈ G.columns (G.comp i) := h.succAbove_mem_columns_iff i
  rw [alexanderNum_eq_maslovSum, alexanderNum_eq_maslovSum, hcard,
    maslovSum_insertPoint (⇑G.O) (⇑G'.O) x (G.X.symm j) j p rX rO h.col hrows h.O_succAbove
      h.O_new,
    maslovSum_insertPoint (⇑G.X) (⇑G'.X) x (G.X.symm j) j p rO rX h.col h.rows h.X_succAbove
      h.X_new]
  by_cases hq : G.O.symm j ∈ G.columns (G.comp i)
  · -- the new column lies on the component: its `O` belongs to the first placement, its `X` to
    -- the second
    have hp' : p ∈ G'.columns (G'.comp (p.succAbove i)) := (h.new_mem_columns_iff i).2 hq
    have hc : G.X.symm j ∈ G.columns (G.comp i) := hcq.2 hq
    have hf₁ : ∀ i', (G'.columns (G'.comp (p.succAbove i))).piecewise (⇑G'.O) (⇑G'.X)
        (p.succAbove i') =
        splitRow j rO ((G.columns (G.comp i)).piecewise (⇑G.O) (⇑G.X) i') := by
      intro i'
      by_cases hi' : i' ∈ G.columns (G.comp i)
      · rw [Finset.piecewise_eq_of_mem _ _ _ ((hmem i').2 hi'),
          Finset.piecewise_eq_of_mem _ _ _ hi', h.O_succAbove]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ fun h' => hi' ((hmem i').1 h'),
          Finset.piecewise_eq_of_notMem _ _ _ hi', h.X_succAbove]
        exact splitRow_of_ne (fun h' => hi' (hX i' h' ▸ hc)) _ _
    have hf₂ : ∀ i', (G'.columns (G'.comp (p.succAbove i))).piecewise (⇑G'.X) (⇑G'.O)
        (p.succAbove i') =
        splitRow j rX ((G.columns (G.comp i)).piecewise (⇑G.X) (⇑G.O) i') := by
      intro i'
      by_cases hi' : i' ∈ G.columns (G.comp i)
      · rw [Finset.piecewise_eq_of_mem _ _ _ ((hmem i').2 hi'),
          Finset.piecewise_eq_of_mem _ _ _ hi', h.X_succAbove]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ fun h' => hi' ((hmem i').1 h'),
          Finset.piecewise_eq_of_notMem _ _ _ hi', h.O_succAbove]
        exact splitRow_of_ne (fun h' => hi' (hO i' h' ▸ hq)) _ _
    rw [maslovSum_insertPoint _ _ x (G.X.symm j) j p rX rO h.col hrows hf₁
        (by rw [Finset.piecewise_eq_of_mem _ _ _ hp', h.O_new]),
      maslovSum_insertPoint _ _ x (G.X.symm j) j p rO rX h.col h.rows hf₂
        (by rw [Finset.piecewise_eq_of_mem _ _ _ hp', h.X_new]), if_pos hq, if_pos hq]
    ring
  · -- the new column lies on another component: its `X` belongs to the first placement, its
    -- `O` to the second
    have hp' : p ∉ G'.columns (G'.comp (p.succAbove i)) := fun h' =>
      hq ((h.new_mem_columns_iff i).1 h')
    have hc : G.X.symm j ∉ G.columns (G.comp i) := fun h' => hq (hcq.1 h')
    have hf₁ : ∀ i', (G'.columns (G'.comp (p.succAbove i))).piecewise (⇑G'.O) (⇑G'.X)
        (p.succAbove i') =
        splitRow j rX ((G.columns (G.comp i)).piecewise (⇑G.O) (⇑G.X) i') := by
      intro i'
      by_cases hi' : i' ∈ G.columns (G.comp i)
      · rw [Finset.piecewise_eq_of_mem _ _ _ ((hmem i').2 hi'),
          Finset.piecewise_eq_of_mem _ _ _ hi', h.O_succAbove]
        exact splitRow_of_ne (fun h' => hq (hO i' h' ▸ hi')) _ _
      · rw [Finset.piecewise_eq_of_notMem _ _ _ fun h' => hi' ((hmem i').1 h'),
          Finset.piecewise_eq_of_notMem _ _ _ hi', h.X_succAbove]
    have hf₂ : ∀ i', (G'.columns (G'.comp (p.succAbove i))).piecewise (⇑G'.X) (⇑G'.O)
        (p.succAbove i') =
        splitRow j rO ((G.columns (G.comp i)).piecewise (⇑G.X) (⇑G.O) i') := by
      intro i'
      by_cases hi' : i' ∈ G.columns (G.comp i)
      · rw [Finset.piecewise_eq_of_mem _ _ _ ((hmem i').2 hi'),
          Finset.piecewise_eq_of_mem _ _ _ hi', h.X_succAbove]
        exact splitRow_of_ne (fun h' => hc (hX i' h' ▸ hi')) _ _
      · rw [Finset.piecewise_eq_of_notMem _ _ _ fun h' => hi' ((hmem i').1 h'),
          Finset.piecewise_eq_of_notMem _ _ _ hi', h.O_succAbove]
    rw [maslovSum_insertPoint _ _ x (G.X.symm j) j p rO rX h.col h.rows hf₁
        (by rw [Finset.piecewise_eq_of_notMem _ _ _ hp', h.X_new]),
      maslovSum_insertPoint _ _ x (G.X.symm j) j p rX rO h.col hrows hf₂
        (by rw [Finset.piecewise_eq_of_notMem _ _ _ hp', h.O_new]), if_neg hq, if_neg hq]
    ring

/-- First pattern: inserting the new lattice point lowers the Alexander function of the component
of the `O` of the split row by one and keeps the others. -/
theorem StabX.alexander_insertPoint_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (x : Equiv.Perm (Fin n)) (i : Fin n) :
    G'.alexander (insertPoint (G.X.symm j).succ j.succ x) (G'.comp (p.succAbove i)) =
      G.alexander x (G.comp i) - if G.comp i = G.comp (G.O.symm j) then 1 else 0 := by
  have hX : (p = (G.X.symm j).succ ∧ rX = j.succ) ∨
      (p = (G.X.symm j).castSucc ∧ rX = j.castSucc) := by
    have h3 := hB.2.2
    rwa [h.O_new] at h3
  have hO : ¬ ((p = (G.X.symm j).succ ∧ rO = j.succ) ∨
      (p = (G.X.symm j).castSucc ∧ rO = j.castSucc)) := by
    rintro (⟨hp, hr⟩ | ⟨hp, hr⟩)
    · have h2 := hB.2.1
      rw [← hp, h.X_new, hr] at h2
      exact (Fin.castSucc_lt_succ (i := j)).ne' h2
    · have h1 := hB.1
      rw [← hp, h.X_new, hr] at h1
      exact (Fin.castSucc_lt_succ (i := j)).ne h1
  have hmem : G.O.symm j ∈ G.columns (G.comp i) ↔ G.comp i = G.comp (G.O.symm j) := by
    rw [mem_columns, eq_comm]
  rw [alexander_eq_mkRat, alexander_eq_mkRat, h.alexanderNum_insertPoint x i, if_pos hX,
    if_neg hO]
  simp only [hmem]
  split_ifs with hq
  · rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
    push_cast
    ring
  · rw [sub_zero, sub_zero]

/-- Second pattern: inserting the new lattice point keeps the Alexander functions. -/
theorem StabX.alexander_insertPoint_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (x : Equiv.Perm (Fin n)) (i : Fin n) :
    G'.alexander (insertPoint (G.X.symm j).succ j.succ x) (G'.comp (p.succAbove i)) =
      G.alexander x (G.comp i) := by
  have hX : ¬ ((p = (G.X.symm j).succ ∧ rX = j.succ) ∨
      (p = (G.X.symm j).castSucc ∧ rX = j.castSucc)) := by
    have h3 := hB.2.2
    rw [h.O_new] at h3
    rintro (⟨hp, hr⟩ | ⟨hp, hr⟩)
    · rcases h3 with ⟨hp', -⟩ | ⟨-, hr'⟩
      · rw [hp] at hp'
        exact (Fin.castSucc_lt_succ (i := G.X.symm j)).ne' hp'
      · rw [hr] at hr'
        exact (Fin.castSucc_lt_succ (i := j)).ne' hr'
    · rcases h3 with ⟨-, hr'⟩ | ⟨hp', -⟩
      · rw [hr] at hr'
        exact (Fin.castSucc_lt_succ (i := j)).ne hr'
      · rw [hp] at hp'
        exact (Fin.castSucc_lt_succ (i := G.X.symm j)).ne hp'
  have hO : (p = (G.X.symm j).succ ∧ rO = j.succ) ∨
      (p = (G.X.symm j).castSucc ∧ rO = j.castSucc) := by
    rcases h.col with hp | hp
    · right
      refine ⟨hp, ?_⟩
      rw [← h.X_new, hp]
      exact hB.1
    · left
      refine ⟨hp, ?_⟩
      rw [← h.X_new, hp]
      exact hB.2.1
  rw [alexander_eq_mkRat, alexander_eq_mkRat, h.alexanderNum_insertPoint x i, if_neg hX,
    if_pos hO]
  split_ifs with hq
  · norm_num
  · rw [sub_zero]

end Diagram

end Grid
