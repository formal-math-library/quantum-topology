/-
The derivatives of the potential of a gathered merged grid in the cut variables.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedLines
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedDeletion

/-!
# The relations of a gathered merged grid

With the variables cut the corner of the gathered grid has weight zero, and so do the products of
the first column and the last row.  Away from these the derivatives of the potential are the
images of those before gathering; at a cell of the first column it is the product of the row
outside the cut left ends, and at a cell of the last row minus that of the column outside the cut
top rows.

## Main results

* `Grid.BraidGrid.IsCutVertex.potentialDerivative_inner`,
  `Grid.BraidGrid.IsCutVertex.potentialDerivative_wingCol`,
  `Grid.BraidGrid.IsCutVertex.potentialDerivative_wingRow`,
  `Grid.BraidGrid.IsCutVertex.potential_cutWeight`.
-/

open Finset Function MvPolynomial Dowlin

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {ts : List (Fin w.length)} {N Q : ℕ}
  {W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ} {d : Fin N × Fin N → ℕ}
  {col row : Fin (size w) → Fin N}

variable (w) in
/-- The weights of the gathered grid in the cut variables. -/
noncomputable abbrev cutWeight (n Q : ℕ) (W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ) :
    Fin (Q + 1) × Fin (Q + 1) → MvPolynomial (CutVar w n) ℚ :=
  foldWeight (colFold (Nat.succ_pos Q) (n - 1)) (rowFold (Nat.succ_pos Q)) (cutHom w n ∘ W)

/-- The product of a row outside the cut left ends. -/
noncomputable def rowRest (n : ℕ) (W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ) (y : Fin N) :
    MvPolynomial (Fin (size w)) ℚ :=
  ∏ x ∈ univ.filter (fun x : Fin N => n ≤ (x : ℕ)), W (x, y)

/-- The product of a column outside the cut top rows. -/
noncomputable def colRest (n : ℕ) (W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ) (x : Fin N) :
    MvPolynomial (Fin (size w)) ℚ :=
  ∏ y ∈ univ.filter (fun y : Fin N => (y : ℕ) + n < N), W (x, y)

namespace IsCutVertex

variable (h : IsCutVertex w n ts W d col row) (hN : Q + 1 + (n - 1) = N)

include h hN

/-- The gathered columns are those before `n`. -/
theorem colFold_eq_zero_iff (x : Fin N) :
    colFold (Nat.succ_pos Q) (n - 1) x = 0 ↔ (x : ℕ) < n := by
  have := h.pos
  have := x.isLt
  rw [Fin.ext_iff, val_colFold, Fin.val_zero]
  omega

/-- The gathered rows are those from `N - n` on. -/
theorem rowFold_eq_last_iff (y : Fin N) :
    rowFold (Nat.succ_pos Q) y = Fin.last Q ↔ N ≤ (y : ℕ) + n := by
  have := h.pos
  have := y.isLt
  rw [Fin.ext_iff, val_rowFold, Fin.val_last]
  omega

/-- **The corner has weight zero.** -/
theorem cutWeight_corner : cutWeight w n Q W (0, Fin.last Q) = 0 := by
  let k : Fin m := ⟨0, h.pos.trans_le h.le⟩
  refine prod_eq_zero (i := (col (colIdx w (.left k)), row (rowIdx w (.top k))))
    (mem_filter.2 ⟨mem_univ _, (h.gatherCol_eq_zero_iff hN).2 ⟨k, h.pos, rfl⟩,
      (h.gatherRow_eq_last_iff hN).2 ⟨k, h.pos, rfl⟩⟩) ?_
  have hc : ∀ t ∈ ts, colIdx w (.left k) ∉ pointCols (blockPoint w t) :=
    colIdx_notMem_of_ne ts fun _ _ => by simp
  have e := h.weight_eq _ _ hc (IsMergedVertex.X_notMem hc)
  rw [Diagram.markWeight_X, diagram_X, show rowX w (oriented w) (.left k) = .top k from rfl,
    symm_O_rowIdx] at e
  rw [comp_apply, e, map_add, cutHom_X_left w (k := k) h.pos,
    show colO w (.top k) = .right k from rfl,
    show (X (colIdx w (.right k)) : MvPolynomial (Fin (size w)) ℚ) =
      X (⟨colIdx w (.right k), fun _ _ e => by simp at e⟩ : CutVar w n).1 from rfl, cutHom_X,
    neg_add_cancel]

/-- The product of a row outside the last. -/
theorem cutWeight_row {y : Fin N} (hy : (y : ℕ) + n < N) :
    ∏ p, cutWeight w n Q W (p, rowFold (Nat.succ_pos Q) y) =
      cutHom w n (∏ x, W (x, y)) := by
  rw [cutWeight, prod_foldWeight_row (y := y) _ fun y' e =>
    rowFold_inj hN (fun e' => by rw [h.rowFold_eq_last_iff hN] at e'; omega) e, map_prod]
  rfl

/-- The product of a column outside the first. -/
theorem cutWeight_col {x : Fin N} (hx : n ≤ (x : ℕ)) :
    ∏ p, cutWeight w n Q W (colFold (Nat.succ_pos Q) (n - 1) x, p) =
      cutHom w n (∏ y, W (x, y)) := by
  rw [cutWeight, prod_foldWeight_col (x := x) _ fun x' e =>
    colFold_inj hN (fun e' => by rw [h.colFold_eq_zero_iff hN] at e'; omega) e, map_prod]
  rfl

/-- **A derivative away from the wings** is that before gathering. -/
theorem potentialDerivative_inner {x y : Fin N} (hx : n ≤ (x : ℕ)) (hy : (y : ℕ) + n < N) :
    potentialDerivative (cutWeight w n Q W)
        (colFold (Nat.succ_pos Q) (n - 1) x, rowFold (Nat.succ_pos Q) y) =
      cutHom w n (potentialDerivative W (x, y)) := by
  have hx' : ∀ x', colFold (Nat.succ_pos Q) (n - 1) x' = colFold (Nat.succ_pos Q) (n - 1) x ↔
      x' = x := fun x' => ⟨fun e => colFold_inj hN
        (fun e' => by rw [h.colFold_eq_zero_iff hN] at e'; omega) e, fun e => by rw [e]⟩
  have hy' : ∀ y', rowFold (Nat.succ_pos Q) y' = rowFold (Nat.succ_pos Q) y ↔ y' = y :=
    fun y' => ⟨fun e => rowFold_inj hN
        (fun e' => by rw [h.rowFold_eq_last_iff hN] at e'; omega) e, fun e => by rw [e]⟩
  rw [potentialDerivative, potentialDerivative, cutWeight, ← foldWeight_update _ _ hx' hy',
    prod_foldWeight_row (y := y) _ fun y' e => (hy' y').1 e,
    prod_foldWeight_col (x := x) _ fun x' e => (hx' x').1 e, map_sub, map_prod, map_prod]
  simp only [← map_one (cutHom w n)]
  rw [← comp_update]
  rfl

/-- **A derivative in the first column** is the product of the row outside the cut left ends. -/
theorem potentialDerivative_wingCol {y : Fin N} (hy : (y : ℕ) + n < N) :
    potentialDerivative (cutWeight w n Q W) (0, rowFold (Nat.succ_pos Q) y) =
      cutHom w n (rowRest n W y) := by
  have hne : rowFold (Nat.succ_pos Q) y ≠ Fin.last Q := fun e => by
    rw [h.rowFold_eq_last_iff hN] at e
    omega
  have hcol : ∏ p, update (cutWeight w n Q W) (0, rowFold (Nat.succ_pos Q) y) 1 (0, p) = 0 :=
    prod_eq_zero (mem_univ (Fin.last Q)) (by
      rw [update_of_ne fun e => hne (congrArg Prod.snd e).symm, h.cutWeight_corner hN])
  rw [potentialDerivative, hcol, sub_zero]
  let V : Fin N × Fin N → MvPolynomial (CutVar w n) ℚ := fun z =>
    if n ≤ (z.1 : ℕ) then cutHom w n (W z) else 1
  have hV : ∀ p, update (cutWeight w n Q W) (0, rowFold (Nat.succ_pos Q) y) 1
      (p, rowFold (Nat.succ_pos Q) y) = foldWeight (colFold (Nat.succ_pos Q) (n - 1))
        (rowFold (Nat.succ_pos Q)) V (p, rowFold (Nat.succ_pos Q) y) := fun p => by
    by_cases hp : p = 0
    · subst hp
      rw [update_self]
      exact (prod_eq_one fun z hz => if_neg (by
        have := (h.colFold_eq_zero_iff hN z.1).1 (mem_filter.1 hz).2.1
        omega)).symm
    · rw [update_of_ne fun e => hp (congrArg Prod.fst e)]
      refine prod_congr rfl fun z hz => ?_
      rw [comp_apply]
      refine (if_pos ?_).symm
      by_contra hlt
      exact hp ((mem_filter.1 hz).2.1.symm.trans ((h.colFold_eq_zero_iff hN z.1).2 (by omega)))
  rw [prod_congr rfl fun p _ => hV p, prod_foldWeight_row (y := y) _ fun y' e =>
    rowFold_inj hN hne e, rowRest, map_prod, prod_filter]

/-- **A derivative in the last row** is minus the product of the column outside the cut top
rows. -/
theorem potentialDerivative_wingRow {x : Fin N} (hx : n ≤ (x : ℕ)) :
    potentialDerivative (cutWeight w n Q W) (colFold (Nat.succ_pos Q) (n - 1) x, Fin.last Q) =
      -cutHom w n (colRest n W x) := by
  have hne : colFold (Nat.succ_pos Q) (n - 1) x ≠ 0 := fun e => by
    rw [h.colFold_eq_zero_iff hN] at e
    omega
  have hrow : ∏ p, update (cutWeight w n Q W)
      (colFold (Nat.succ_pos Q) (n - 1) x, Fin.last Q) 1 (p, Fin.last Q) = 0 :=
    prod_eq_zero (mem_univ (0 : Fin (Q + 1))) (by
      rw [update_of_ne fun e => hne (congrArg Prod.fst e).symm, h.cutWeight_corner hN])
  rw [potentialDerivative, hrow, zero_sub]
  congr 1
  let V : Fin N × Fin N → MvPolynomial (CutVar w n) ℚ := fun z =>
    if (z.2 : ℕ) + n < N then cutHom w n (W z) else 1
  have hV : ∀ p, update (cutWeight w n Q W) (colFold (Nat.succ_pos Q) (n - 1) x, Fin.last Q) 1
      (colFold (Nat.succ_pos Q) (n - 1) x, p) = foldWeight (colFold (Nat.succ_pos Q) (n - 1))
        (rowFold (Nat.succ_pos Q)) V (colFold (Nat.succ_pos Q) (n - 1) x, p) := fun p => by
    by_cases hp : p = Fin.last Q
    · subst hp
      rw [update_self]
      exact (prod_eq_one fun z hz => if_neg (by
        have := (h.rowFold_eq_last_iff hN z.2).1 (mem_filter.1 hz).2.2
        omega)).symm
    · rw [update_of_ne fun e => hp (congrArg Prod.snd e)]
      refine prod_congr rfl fun z hz => ?_
      rw [comp_apply]
      refine (if_pos ?_).symm
      by_contra hlt
      exact hp ((mem_filter.1 hz).2.2.symm.trans ((h.rowFold_eq_last_iff hN z.2).2 (by omega)))
  rw [prod_congr rfl fun p _ => hV p, prod_foldWeight_col (x := x) _ fun x' e =>
    colFold_inj hN hne e, colRest, map_prod, prod_filter]

omit hN in
/-- A cut top row has product zero. -/
theorem cutHom_row_top {k : Fin m} (hk : (k : ℕ) < n) :
    cutHom w n (∏ x, W (x, row (rowIdx w (.top k)))) = 0 := by
  rw [h.row_prod _ (rowIdx_notMem_of_ne ts fun _ _ => by simp)]
  conv_lhs => rw [← (diagram w (oriented w)).O.apply_symm_apply (rowIdx w (.top k))]
  rw [Diagram.prod_markWeight_row, Equiv.apply_symm_apply, symm_O_rowIdx,
    show (diagram w (oriented w)).X.symm (rowIdx w (.top k)) = colIdx w (.left k) by
      rw [Equiv.symm_apply_eq, diagram_X]; rfl,
    show colO w (.top k) = .right k from rfl, map_mul, map_add, cutHom_X_left w hk,
    show (X (colIdx w (.right k)) : MvPolynomial (Fin (size w)) ℚ) =
      X (⟨colIdx w (.right k), fun _ _ e => by simp at e⟩ : CutVar w n).1 from rfl, cutHom_X,
    neg_add_cancel, mul_zero]

omit hN in
/-- A cut left end has product zero. -/
theorem cutHom_col_left {k : Fin m} (hk : (k : ℕ) < n) :
    cutHom w n (∏ y, W (col (colIdx w (.left k)), y)) = 0 := by
  rw [h.col_prod _ (colIdx_notMem_of_ne ts fun _ _ => by simp), Diagram.prod_markWeight_col,
    diagram_X, show rowX w (oriented w) (.left k) = .top k from rfl, symm_O_rowIdx,
    show colO w (.top k) = .right k from rfl, map_mul, map_add, cutHom_X_left w hk,
    show (X (colIdx w (.right k)) : MvPolynomial (Fin (size w)) ℚ) =
      X (⟨colIdx w (.right k), fun _ _ e => by simp at e⟩ : CutVar w n).1 from rfl, cutHom_X,
    neg_add_cancel, mul_zero]

/-- **The potential of the gathered grid** is the image of that before gathering. -/
theorem potential_cutWeight : potential (cutWeight w n Q W) = cutHom w n (potential W) := by
  rw [potential, potential, sum_sub_distrib, sum_sub_distrib, map_sub, map_sum, map_sum]
  congr 1
  · rw [← sum_fiberwise univ (rowFold (Nat.succ_pos Q) (N := N))
      fun y => cutHom w n (∏ x, W (x, y))]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = Fin.last Q
    · subst hb
      rw [prod_eq_zero (mem_univ (0 : Fin (Q + 1))) (h.cutWeight_corner hN)]
      refine (sum_eq_zero fun y hy => ?_).symm
      obtain ⟨y, rfl⟩ := h.row_surjective y
      obtain ⟨k, hk, rfl⟩ := (h.gatherRow_eq_last_iff hN).1 (mem_filter.1 hy).2
      exact h.cutHom_row_top hk
    · obtain ⟨y, rfl⟩ : ∃ y : Fin N, rowFold (Nat.succ_pos Q) y = b :=
        ⟨⟨b, by omega⟩, Fin.ext (by simp only [val_rowFold]; omega)⟩
      have hy : (y : ℕ) + n < N := by
        by_contra hge
        exact hb ((h.rowFold_eq_last_iff hN y).2 (by omega))
      rw [h.cutWeight_row hN hy, sum_eq_single y (fun y' hy' hne =>
        absurd (rowFold_inj hN hb (mem_filter.1 hy').2) hne) (by simp)]
  · rw [← sum_fiberwise univ (colFold (Nat.succ_pos Q) (n - 1) (N := N))
      fun x => cutHom w n (∏ y, W (x, y))]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · subst hb
      rw [prod_eq_zero (mem_univ (Fin.last Q)) (h.cutWeight_corner hN)]
      refine (sum_eq_zero fun x hx => ?_).symm
      obtain ⟨x, rfl⟩ := h.col_surjective x
      obtain ⟨k, hk, rfl⟩ := (h.gatherCol_eq_zero_iff hN).1 (mem_filter.1 hx).2
      exact h.cutHom_col_left hk
    · have hb' : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
      obtain ⟨x, rfl⟩ : ∃ x : Fin N, colFold (Nat.succ_pos Q) (n - 1) x = b :=
        ⟨⟨b + (n - 1), by omega⟩, Fin.ext (by simp only [val_colFold]; omega)⟩
      have hx : n ≤ (x : ℕ) := by
        by_contra hlt
        exact hb ((h.colFold_eq_zero_iff hN x).2 (by omega))
      rw [h.cutWeight_col hN hx, sum_eq_single x (fun x' hx' hne =>
        absurd (colFold_inj hN hb (mem_filter.1 hx').2) hne) (by simp)]

end IsCutVertex

end Grid.BraidGrid
