/-
The column and the row of the weights of type D as chains of labels.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Chain
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Labels
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.TypeD

/-!
# The column and the row in type D

* `TubaWenzl.isChain_col`: the weights `ε 0 + … + ε (j - 1)`, `j < n`, are a chain of labels.
* `TubaWenzl.isChain_row`: the weights `j ε 0`, `j ≤ M`, are a chain of labels.
-/

namespace TubaWenzl

variable {m M : ℕ}

/-- A column as a vertex. -/
abbrev colVertex (m : ℕ) (hM : 3 ≤ M) (j : ℕ) : weightsD (m + 3) M :=
  ⟨colWeight (m + 3) j, colWeight_mem (by omega) _ _⟩

/-- A column with one more box in the first row as a vertex. -/
abbrev colSide (m : ℕ) (hM : 3 ≤ M) (j : ℕ) : weightsD (m + 3) M :=
  ⟨colWeight (m + 3) (j + 1) + Pi.single 0 1, colWeight_add_mem hM (by omega)⟩

/-- The values of a column. -/
theorem colWeight_apply {n : ℕ} (j : ℕ) {i : ℕ} (hi : i < n) :
    colWeight n j ⟨i, hi⟩ = if i < j then 1 else 0 := rfl

/-- **The column is a chain of labels.** -/
theorem isChain_col (hM : 3 ≤ M) :
    IsChain (vectorNbr (weightsD (m + 3) M)) (colVertex m hM) (colSide m hM) (m + 2) where
  mem j hj := mem_vectorNbr.2 (vectorStep_colWeight (by omega))
  ne j hj e := by
    have := congrFun (congrArg Subtype.val e) ⟨j, by omega⟩
    simp only [colWeight_apply] at this
    split_ifs at this <;> omega
  unique j hj y hy hz := by
    refine Subtype.ext ?_
    have hz' := mem_vectorNbr.1 hz
    rcases eq_of_step_colWeight (by omega) y.2 (mem_vectorNbr.1 hy) with ⟨h0, e⟩ | e | e | ⟨h0, -⟩
    · have := (e ▸ hz').index_eq (a := ⟨j - 1, by omega⟩) (b := ⟨j, by omega⟩)
        (by simp only [colWeight]; split_ifs <;> omega)
        (by simp only [colWeight]; split_ifs <;> omega)
      simp only [Fin.mk.injEq] at this
      omega
    · exact e
    · rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact e.trans (colWeight_succ (by omega)).symm
      have := (e ▸ hz').index_eq (a := 0) (b := ⟨j, by omega⟩)
        (by simp only [add_single_apply, colWeight, Fin.val_zero]; split_ifs <;> omega)
        (by simp only [add_single_apply, colWeight, Fin.val_zero]; split_ifs <;> omega)
      simp only [Fin.ext_iff, Fin.val_zero] at this
      omega
    · omega
  side_mem j hj := mem_vectorNbr.2 ⟨0, Or.inl rfl⟩
  side_ne j hj := by
    constructor <;>
    · intro e
      have := congrFun (congrArg Subtype.val e) 0
      simp only [add_single_apply, colWeight, Fin.val_zero] at this
      split_ifs at this <;> omega
  nb_eq j hj y hy := by
    rcases eq_of_step_colWeight (by omega) y.2 (mem_vectorNbr.1 hy) with ⟨-, e⟩ | e | e | ⟨h0, -⟩
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Subtype.ext e))
    · omega

/-- **The row is a chain of labels.** -/
theorem exists_isChain_row (m M : ℕ) : ∃ x s : ℕ → weightsD (m + 3) M,
    (∀ j ≤ M, (x j).1 = rowWeight (m + 3) j) ∧
      (∀ j, j + 1 < M → (s j).1 = rowWeight (m + 3) (j + 1) + Pi.single 1 1) ∧
        IsChain (vectorNbr (weightsD (m + 3) M)) x s M := by
  have hx (j : ℕ) : ∃ x : weightsD (m + 3) M, j ≤ M → x.1 = rowWeight (m + 3) j := by
    by_cases h : j ≤ M
    · exact ⟨⟨_, rowWeight_mem_iff.2 h⟩, fun _ => rfl⟩
    · exact ⟨⟨_, rowWeight_mem_iff.2 M.zero_le⟩, fun h' => absurd h' h⟩
  have hs (j : ℕ) : ∃ s : weightsD (m + 3) M,
      j + 1 < M → s.1 = rowWeight (m + 3) (j + 1) + Pi.single 1 1 := by
    by_cases h : j + 1 < M
    · exact ⟨⟨_, (rowWeight_add_mem_iff (by omega)).2 h⟩, fun _ => rfl⟩
    · exact ⟨⟨_, rowWeight_mem_iff.2 M.zero_le⟩, fun h' => absurd h' h⟩
  choose x hx using hx
  choose s hs using hs
  refine ⟨x, s, hx, hs, ⟨fun j hj => ?_, fun j hj e => ?_, fun j hj y hy hz => ?_, fun j hj => ?_,
    fun j hj => ?_, fun j hj y hy => ?_⟩⟩
  · rw [mem_vectorNbr, hx _ (by omega), hx _ (by omega)]
    exact vectorStep_rowWeight j
  · have := congrFun (congrArg Subtype.val e) 0
    rw [hx _ (by omega), hx _ (by omega)] at this
    simp only [rowWeight, Fin.val_zero, if_true] at this
    omega
  · have hz' := mem_vectorNbr.1 hz
    have hy' := mem_vectorNbr.1 hy
    rw [hx _ (by omega)] at hz' hy'
    refine Subtype.ext ?_
    rw [hx _ (by omega)]
    rcases eq_of_step_rowWeight y.2 hy' with ⟨h0, e⟩ | e | e
    · obtain ⟨i, h | h⟩ := e ▸ hz' <;>
      · have := congrFun h 0
        simp only [add_single_apply, sub_single_apply, rowWeight, Fin.val_zero, if_true] at this
        split_ifs at this <;> omega
    · exact e
    · have := (e ▸ hz').index_eq (a := 0) (b := 1)
        (by
          simp only [add_single_apply, rowWeight, Fin.val_zero, Fin.val_one, if_true, zero_ne_one,
            if_false]
          omega)
        (by
          simp only [add_single_apply, rowWeight, Fin.val_one, if_true, one_ne_zero, if_false]
          omega)
      exact absurd this zero_ne_one
  · rw [mem_vectorNbr, hx _ (by omega), hs _ (by omega)]
    exact ⟨1, Or.inl rfl⟩
  · rw [ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff, hs _ hj, hx _ (by omega), hx _ (by omega)]
    constructor <;>
    · intro e
      have := congrFun e 1
      simp only [add_single_apply, rowWeight, Fin.val_one, if_true, one_ne_zero, if_false] at this
      omega
  · have hy' := mem_vectorNbr.1 hy
    rw [hx _ (by omega)] at hy'
    rw [Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, hs _ hj, hx _ (by omega),
      hx _ (by omega)]
    rcases eq_of_step_rowWeight y.2 hy' with ⟨-, e⟩ | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

end TubaWenzl
