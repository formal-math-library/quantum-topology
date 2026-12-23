/-
The components of the link of a grid diagram and of its stabilization next to an `X`.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.StabilizationDefs

/-!
# Stabilization: the components of the link

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`.  The link of `G'` runs through the columns as the link of `G` does, except that it visits the
new column right after the column of the `O` of the split row.  Hence two old columns lie on the
same component of `G'` exactly when they lie on the same component of `G`
(`Grid.Diagram.StabX.comp_succAbove_eq_iff`), and the new column lies on the component of the `O`
of the split row (`Grid.Diagram.StabX.comp_new`).  Consequently the set of the columns of a
component of `G'` is the set of the old columns of the corresponding component of `G`, together
with the new column for the component of the `O` of the split row
(`Grid.Diagram.StabX.columns_comp_succAbove`), the number of `O`s on a component grows by one
for that component only (`Grid.Diagram.StabX.numO_comp_succAbove`).  The sums of the exponents
of a generator over the columns of a component are kept when the exponents of a generator of `G`
are moved to the old columns of `G'`, with exponent zero at the new column
(`Grid.Diagram.StabX.sum_columns_insertNth`), and when the exponents of a generator of `G'` are
moved back, the exponent of the new column being added to that of the column of the `O` of the
split row (`Grid.Diagram.StabX.sum_columns_proj`).
-/

namespace Grid

namespace Diagram

variable {n : ℕ} {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- In a stabilization next to an `X`, the link of the stabilized diagram passes from the column
of the `O` of the split row to the new column. -/
theorem StabX.next_succAbove_symm (h : G.StabX G' j p rO rX) :
    G'.next (p.succAbove (G.O.symm j)) = p := by
  rw [next_apply, Equiv.symm_apply_eq, h.O_succAbove_symm, h.X_new]

/-- The new column lies on the component of the `O` of the split row. -/
theorem StabX.comp_new (h : G.StabX G' j p rO rX) :
    G'.comp p = G'.comp (p.succAbove (G.O.symm j)) := by
  have h1 := G'.comp_next (p.succAbove (G.O.symm j))
  rwa [h.next_succAbove_symm] at h1

/-- Two old columns lie on the same component of the stabilized diagram exactly when they lie on
the same component of the original diagram. -/
theorem StabX.comp_succAbove_eq_iff (h : G.StabX G' j p rO rX) (i i' : Fin n) :
    G'.comp (p.succAbove i) = G'.comp (p.succAbove i') ↔ G.comp i = G.comp i' := by
  obtain ⟨e, he⟩ := exists_equiv_component_of_splitRow p j rO rX
    (fun r => if r < j then r.castSucc else r.succ) h.O_succAbove h.X_succAbove h.O_new h.X_new
  rw [← he, ← he, e.apply_eq_iff_eq]

/-- An old column lies on the component of an old column in the stabilized diagram exactly when
it does in the original diagram. -/
theorem StabX.succAbove_mem_columns_iff (h : G.StabX G' j p rO rX) (i i' : Fin n) :
    p.succAbove i' ∈ G'.columns (G'.comp (p.succAbove i)) ↔ i' ∈ G.columns (G.comp i) := by
  rw [mem_columns, mem_columns, h.comp_succAbove_eq_iff]

/-- The new column lies on the component of an old column in the stabilized diagram exactly when
the `O` of the split row lies on the component of that column in the original diagram. -/
theorem StabX.new_mem_columns_iff (h : G.StabX G' j p rO rX) (i : Fin n) :
    p ∈ G'.columns (G'.comp (p.succAbove i)) ↔ G.O.symm j ∈ G.columns (G.comp i) := by
  rw [mem_columns, mem_columns, h.comp_new, h.comp_succAbove_eq_iff]

/-- The columns of a component of the stabilized diagram: the old columns of the component, and
the new column if the `O` of the split row lies on the component. -/
theorem StabX.columns_comp_succAbove (h : G.StabX G' j p rO rX) (i : Fin n) :
    G'.columns (G'.comp (p.succAbove i)) =
      if G.O.symm j ∈ G.columns (G.comp i) then
        insert p ((G.columns (G.comp i)).map (Fin.succAboveEmb p))
      else (G.columns (G.comp i)).map (Fin.succAboveEmb p) := by
  ext a
  rcases eq_or_ne a p with rfl | ha
  · rw [h.new_mem_columns_iff]
    split_ifs with hq
    · exact iff_of_true hq (Finset.mem_insert_self _ _)
    · refine iff_of_false hq fun hmem => ?_
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hmem
      exact Fin.succAbove_ne a b hb
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
    rw [h.succAbove_mem_columns_iff]
    have hb : p.succAbove b ∈ (G.columns (G.comp i)).map (Fin.succAboveEmb p) ↔
        b ∈ G.columns (G.comp i) :=
      Finset.mem_map' (Fin.succAboveEmb p)
    split_ifs
    · rw [Finset.mem_insert, hb]
      exact ⟨Or.inr, fun h' => h'.resolve_left ha⟩
    · exact hb.symm

/-- The number of `O`s on a component of the stabilized diagram: one more than before for the
component of the `O` of the split row, the same for the others. -/
theorem StabX.numO_comp_succAbove (h : G.StabX G' j p rO rX) (i : Fin n) :
    G'.numO (G'.comp (p.succAbove i)) =
      G.numO (G.comp i) + if G.O.symm j ∈ G.columns (G.comp i) then 1 else 0 := by
  unfold numO
  rw [h.columns_comp_succAbove]
  split_ifs with hq
  · rw [Finset.card_insert_of_notMem, Finset.card_map]
    intro hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hmem
    exact Fin.succAbove_ne p b hb
  · rw [Finset.card_map, add_zero]

/-- Every component of the stabilized diagram passes through an old column. -/
theorem StabX.exists_comp_succAbove_eq (h : G.StabX G' j p rO rX) (c' : G'.Component) :
    ∃ i : Fin n, G'.comp (p.succAbove i) = c' := by
  obtain ⟨i', rfl⟩ := G'.comp_surjective c'
  rcases eq_or_ne i' p with rfl | hi'
  · exact ⟨G.O.symm j, h.comp_new.symm⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi'
    exact ⟨i, rfl⟩

/-- The component of an old column is that of the new column exactly when the old column lies on
the component of the `O` of the split row. -/
theorem StabX.comp_succAbove_eq_comp_new_iff (h : G.StabX G' j p rO rX) (i : Fin n) :
    G'.comp (p.succAbove i) = G'.comp p ↔ G.comp i = G.comp (G.O.symm j) := by
  rw [h.comp_new, h.comp_succAbove_eq_iff]

/-- The exponents of an included generator on the columns of a component add up to those of the
generator on the columns of the corresponding component. -/
theorem StabX.sum_columns_insertNth (h : G.StabX G' j p rO rX) (i₀ : Fin n) (m : Fin n → ℕ) :
    ∑ i' ∈ G'.columns (G'.comp (p.succAbove i₀)),
        (((Fin.insertNth p 0 m : Fin (n + 1) → ℕ) i' : ℕ) : ℚ) =
      ∑ i ∈ G.columns (G.comp i₀), (m i : ℚ) := by
  unfold columns
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Nat.cast_zero, ite_self,
    zero_add]
  exact Finset.sum_congr rfl fun i _ => if_congr (h.comp_succAbove_eq_iff i i₀) rfl rfl

/-- The exponents of a projected generator on the columns of a component add up to those of the
generator on the columns of the corresponding component of the stabilized diagram. -/
theorem StabX.sum_columns_proj (h : G.StabX G' j p rO rX) (i₀ : Fin n) (m' : Fin (n + 1) → ℕ) :
    ∑ i ∈ G.columns (G.comp i₀),
        ((m' (p.succAbove i) + if i = G.O.symm j then m' p else 0 : ℕ) : ℚ) =
      ∑ i' ∈ G'.columns (G'.comp (p.succAbove i₀)), (m' i' : ℚ) := by
  unfold columns
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ p]
  have h1 : ∀ i : Fin n, (if G.comp i = G.comp i₀ then
      ((m' (p.succAbove i) + if i = G.O.symm j then m' p else 0 : ℕ) : ℚ) else 0) =
      (if G'.comp (p.succAbove i) = G'.comp (p.succAbove i₀) then (m' (p.succAbove i) : ℚ) else 0)
        + (if i = G.O.symm j then (if G.comp i = G.comp i₀ then (m' p : ℚ) else 0) else 0) := by
    intro i
    rw [if_congr (h.comp_succAbove_eq_iff i i₀) rfl rfl]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), add_comm]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [h.comp_new, h.comp_succAbove_eq_iff]

end Diagram

end Grid
