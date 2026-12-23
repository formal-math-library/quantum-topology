import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Stabiliser
import Canon.Published2.JordanType

/-!
# The operator that moves the cells of a Young diagram along the hooks

The proofs use a nilpotent operator with a basis labelled by the cells of a Young diagram `ν` that
moves the basis vectors along the principal hooks of `ν`, from the end of the arm to the diagonal
and on to the end of the leg. This is the official nilpotent operator whose Jordan blocks have the
lengths of the principal hooks as their sizes, for the same basis with other labels.

## Main results

* `Published2.Links.JordanType.exists_patternOp_eq`: the operators agree, for all diagrams and
  bases.
-/

open Module SkeinStructure.PlaneCurve

namespace Published2.Links.JordanType

variable {ν : YoungDiagram}

private theorem lt_rowLen_iff {i j : ℕ} : j < ν.rowLen i ↔ i < ν.colLen j :=
  YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen

/-- There is a diagram with the principal hooks of `ν` as its rows. -/
private theorem exists_hookDiagram (ν : YoungDiagram) : ∃ μ : YoungDiagram, ∀ i j,
    (i, j) ∈ μ.cells ↔ j < ν.rowLen i + ν.colLen i - (2 * i + 1) := by
  have key : ∀ {i j i' j' : ℕ}, i' ≤ i → j' ≤ j → j < ν.rowLen i + ν.colLen i - (2 * i + 1) →
      j' < ν.rowLen i' + ν.colLen i' - (2 * i' + 1) := fun {i j i' j'} hi hj h => by
    have h1 := ν.rowLen_anti i' i hi
    have h2 := ν.colLen_anti i' i hi
    omega
  refine ⟨⟨((Finset.range (ν.colLen 0)) ×ˢ Finset.range (ν.rowLen 0 + ν.colLen 0)).filter
    fun p => p.2 < ν.rowLen p.1 + ν.colLen p.1 - (2 * p.1 + 1), ?_⟩, fun i j => ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h1 : i' ≤ i, h2 : j' ≤ j⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at h ⊢
    exact ⟨⟨by omega, by omega⟩, key h1 h2 h.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    · rw [← lt_rowLen_iff]
      by_contra h0
      have := ν.colLen_anti 0 i (Nat.zero_le i)
      have : ¬ i < ν.colLen 0 := fun h1 => h0 (lt_rowLen_iff.2 h1)
      omega
    · have h1 := ν.rowLen_anti 0 i (Nat.zero_le i)
      have h2 := ν.colLen_anti 0 i (Nat.zero_le i)
      omega

/-- The number of the hook of a cell and the place of the cell on this hook, counted from the end of
the arm. -/
private def place (ν : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.1 ≤ c.2 then (c.1, ν.rowLen c.1 - 1 - c.2)
  else (c.2, ν.rowLen c.2 - 1 - c.2 + (c.1 - c.2))

/-- The cell with a given place on a hook. -/
private def cell (ν : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.2 + c.1 < ν.rowLen c.1 then (c.1, ν.rowLen c.1 - 1 - c.2)
  else (c.2 + (2 * c.1 + 1) - ν.rowLen c.1, c.1)

/-- The inequalities for a cell. -/
private theorem lt_of_mem {i j : ℕ} (h : (i, j) ∈ ν.cells) : j < ν.rowLen i ∧ i < ν.colLen j ∧
    (i ≤ j → i < ν.rowLen i ∧ i < ν.colLen i) ∧ (j ≤ i → j < ν.rowLen j ∧ j < ν.colLen j) := by
  have h1 : j < ν.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 h
  have h2 := lt_rowLen_iff.1 h1
  refine ⟨h1, h2, fun h3 => ?_, fun h3 => ?_⟩
  · exact ⟨h3.trans_lt h1, lt_rowLen_iff.1 (h3.trans_lt h1)⟩
  · exact ⟨lt_rowLen_iff.2 (h3.trans_lt h2), h3.trans_lt h2⟩

private theorem cell_place {i j : ℕ} (hc : (i, j) ∈ ν.cells) :
    cell ν (place ν (i, j)) = (i, j) := by
  obtain ⟨h1, h2, h3, h4⟩ := lt_of_mem hc
  by_cases h : i ≤ j
  · have := h3 h
    rw [place, if_pos h, cell, if_pos (by dsimp only; omega)]
    exact Prod.ext rfl (by dsimp only; omega)
  · have := h4 (by omega)
    rw [place, if_neg h, cell, if_neg (by dsimp only; omega)]
    exact Prod.ext (by dsimp only; omega) rfl

private theorem place_cell {i j : ℕ} (hc : j < ν.rowLen i + ν.colLen i - (2 * i + 1)) :
    place ν (cell ν (i, j)) = (i, j) := by
  have hi : i < ν.rowLen i := by
    rcases Nat.lt_or_ge i (ν.rowLen i) with h | h
    · exact h
    · exact lt_rowLen_iff.2 (by omega)
  by_cases h : j + i < ν.rowLen i
  · rw [cell, if_pos h, place, if_pos (by dsimp only; omega)]
    exact Prod.ext rfl (by dsimp only; omega)
  · rw [cell, if_neg h, place, if_neg (by dsimp only; omega)]
    exact Prod.ext rfl (by dsimp only; omega)

/-- The next cell of the pattern is the next cell of the hook. -/
private theorem place_nextCell {i j : ℕ} (hc : (i, j) ∈ ν.cells)
    (hn : nextCell (i, j) ∈ ν.cells) :
    place ν (nextCell (i, j)) = ((place ν (i, j)).1, (place ν (i, j)).2 + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := lt_of_mem hc
  rcases lt_trichotomy i j with h | rfl | h
  · have := h3 h.le
    rw [nextCell, if_pos h, place, place, if_pos (by dsimp only; omega), if_pos h.le]
    exact Prod.ext rfl (by dsimp only; omega)
  · rw [nextCell, if_neg (lt_irrefl i), place, place, if_neg (by dsimp only; omega), if_pos le_rfl]
    exact Prod.ext rfl (by dsimp only; omega)
  · have := h4 h.le
    rw [nextCell, if_neg (by dsimp only; omega), place, place, if_neg (by dsimp only; omega),
      if_neg (by dsimp only; omega)]
    exact Prod.ext rfl (by dsimp only; omega)

/-- A cell that is not the last of its hook has a next cell. -/
private theorem nextCell_mem {i j : ℕ} (hc : (i, j) ∈ ν.cells)
    (h : (place ν (i, j)).2 + 1 < ν.rowLen (place ν (i, j)).1 + ν.colLen (place ν (i, j)).1 -
      (2 * (place ν (i, j)).1 + 1)) : nextCell (i, j) ∈ ν.cells := by
  obtain ⟨h1, h2, h3, h4⟩ := lt_of_mem hc
  rcases lt_trichotomy i j with h5 | rfl | h5
  · rw [nextCell, if_pos h5]
    exact ν.up_left_mem le_rfl (Nat.sub_le _ _) hc
  · rw [place, if_pos le_rfl] at h
    rw [nextCell, if_neg (lt_irrefl i)]
    refine YoungDiagram.mem_iff_lt_colLen.2 ?_
    dsimp only at h ⊢
    omega
  · have := h4 h5.le
    rw [place, if_neg (by dsimp only; omega)] at h
    rw [nextCell, if_neg (by dsimp only; omega)]
    refine YoungDiagram.mem_iff_lt_colLen.2 ?_
    dsimp only at h ⊢
    omega

/-- **The hook pattern.** For every Young diagram `ν` let `μ` be the diagram whose rows are the
lengths `(rowLen i - i) + (colLen i - i) - 1` of the principal hooks of `ν`. The cells of `ν` are
labelled by those of `μ` so that the operator of the proofs, for every basis with labels in `ν`, is
the official nilpotent operator with Jordan decomposition `μ` for the same basis with its labels in
`μ`. -/
theorem exists_patternOp_eq (ν : YoungDiagram) : ∃ (μ : YoungDiagram) (e : ν.cells ≃ μ.cells),
    (∀ i, μ.rowLen i = ν.rowLen i + ν.colLen i - (2 * i + 1)) ∧
    ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] (b : Basis ν.cells ℂ W),
      patternOp b = Published2.JordanType.nilpotent (b.reindex e) := by
  obtain ⟨μ, hμ⟩ := exists_hookDiagram ν
  have hplace : ∀ c ∈ ν.cells, place ν c ∈ μ.cells := by
    rintro ⟨i, j⟩ hc
    obtain ⟨h1, h2, h3, h4⟩ := lt_of_mem hc
    simp only [place]
    split_ifs with h
    · have := h3 h
      rw [hμ]
      omega
    · have := h4 (by omega)
      rw [hμ]
      omega
  have hcell : ∀ c ∈ μ.cells, cell ν c ∈ ν.cells := by
    rintro ⟨i, j⟩ hc
    rw [hμ] at hc
    simp only [cell]
    split_ifs with h
    · exact YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    · exact YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  let e : ν.cells ≃ μ.cells :=
    { toFun := fun c => ⟨place ν c, hplace c c.2⟩
      invFun := fun c => ⟨cell ν c, hcell c c.2⟩
      left_inv := fun c => Subtype.ext (cell_place c.2)
      right_inv := fun c => Subtype.ext (place_cell ((hμ _ _).1 c.2)) }
  refine ⟨μ, e, fun i => ?_, fun {W} _ _ b => b.ext fun c => ?_⟩
  · exact eq_of_forall_lt_iff fun j => YoungDiagram.mem_iff_lt_rowLen.symm.trans (hμ i j)
  · have he : ∀ c, b c = b.reindex e (e c) := fun c => by simp
    rw [patternOp, Basis.constr_basis, he c, Published2.JordanType.nilpotent, Basis.constr_basis,
      goodNext]
    by_cases h : nextCell c.1 ∈ ν.cells
    · have h1 := place_nextCell c.2 h
      have h2 : ((e c).1.1, (e c).1.2 + 1) ∈ μ.cells := h1 ▸ hplace _ h
      rw [dif_pos h, dif_pos h2, he]
      exact congrArg _ (Subtype.ext h1)
    · have h2 : ((e c).1.1, (e c).1.2 + 1) ∉ μ.cells := fun h1 =>
        h (nextCell_mem c.2 ((hμ _ _).1 h1))
      rw [dif_neg h, dif_neg h2]

end Published2.Links.JordanType
