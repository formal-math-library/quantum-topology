import Canon.Lemmas.Grid.StabilizationSlide
import Canon.Lemmas.Grid.Transpose

/-!
# Grid moves

The proofs about grid diagrams split the official moves of `Canon.Grid.Moves` into kinds.

* A commutation of rows, `Grid.Diagram.IsRowCommutation`, is an official commutation in which the
  rows are permuted (`Published3.Links.GridMoves.isRowCommutation_iff`).
* `Grid.Diagram.IsSplitAt` records the place at which a row is split and a new column inserted; the
  official stabilizations are these splittings
  (`Published3.Links.GridMoves.isStabilization_iff_exists_isSplitAt`).
* `Grid.Diagram.IsColSplit` splits a column and inserts a new row; it is the official stabilization
  of the transposed diagrams (`Published3.Links.GridMoves.isStabilization_transpose_iff`).
-/

namespace Published3.Links.GridMoves

open Grid Grid.Diagram

variable {n : ℕ}

/-- **Commutations of rows.** `G'` arises from `G` by a commutation of two rows exactly when it
arises from `G` by an official commutation and is `G` with its rows permuted. -/
theorem isRowCommutation_iff (G G' : Diagram n) :
    G.IsRowCommutation G' ↔
      G.IsCommutation G' ∧ ∃ σ : Equiv.Perm (Fin n), G'.O = σ * G.O ∧ G'.X = σ * G.X := by
  constructor
  · intro h
    obtain ⟨i, j, -, -, -, hO, hX⟩ := id h
    exact ⟨Or.inr h, Equiv.swap i j, hO, hX⟩
  · rintro ⟨⟨i, j, hij, -, harc, hO, hX⟩ | h, σ, hσO, hσX⟩
    · have hσ : σ = Equiv.swap (G.O i) (G.O j) := by
        rw [Equiv.swap_apply_apply, ← hO, hσO, mul_inv_cancel_right]
      have h1 : G.O j ≠ G.X i := by
        rcases harc with ⟨h, -⟩ | ⟨h, -⟩ <;>
          simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at * <;> omega
      have h2 : σ (G.X i) = G.X j := by
        have := congrArg (fun τ : Equiv.Perm (Fin n) => τ i) (hσX.symm.trans hX)
        simpa using this
      rw [hσ, Equiv.swap_apply_of_ne_of_ne (G.O_ne_X i).symm h1.symm] at h2
      exact absurd (G.X.injective h2) hij.ne
    · exact h

/-- If a diagram arises by splitting the row `j`, its two new rows are `j` and `j + 1`, in one of
the two orders. -/
theorem rows_of_isSplitAt {G : Diagram n} {j : Fin n} {rO rX q : Fin n.succ} {D : Diagram n.succ}
    (h : G.IsSplitAt j rO rX q D) :
    (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc) := by
  obtain ⟨hO, -, hqO, hqX⟩ := h
  have hne : rX ≠ rO := hqO ▸ hqX ▸ D.O_ne_X q
  have hj : D.O (q.succAbove (G.O.symm j)) = rO := by
    rw [hO, Equiv.apply_symm_apply, splitRow_self]
  have key (r : Fin n.succ) (h0 : (r : ℕ) ≠ j) (h1 : (r : ℕ) ≠ j + 1) : rX ≠ r ∧ rO ≠ r := by
    obtain ⟨s, hs, hsr⟩ : ∃ s : Fin n, s ≠ j ∧ splitRow j rO s = r := by
      by_cases hr : (r : ℕ) < j
      · refine ⟨⟨r, hr.trans j.2⟩, fun e => h0 (congrArg Fin.val e), Fin.ext ?_⟩
        rw [val_splitRow_of_ne rO fun e => h0 (congrArg Fin.val e), if_pos hr]
      · have hs : (⟨r - 1, by omega⟩ : Fin n) ≠ j := fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega
        refine ⟨_, hs, Fin.ext ?_⟩
        rw [val_splitRow_of_ne rO hs, if_neg (by simp only; omega)]
        simp only
        omega
    have hr : D.O (q.succAbove (G.O.symm s)) = r := by rw [hO, Equiv.apply_symm_apply, hsr]
    rw [← hr, ← hqO, ← hj]
    exact ⟨fun e => Fin.succAbove_ne _ _ (D.O.injective e).symm,
      fun e => hs (G.O.symm.injective (Fin.succAbove_right_injective (D.O.injective e))).symm⟩
  have h1 : (rX : ℕ) = j ∨ (rX : ℕ) = j + 1 := by
    by_contra! h
    exact (key rX h.1 h.2).1 rfl
  have h2 : (rO : ℕ) = j ∨ (rO : ℕ) = j + 1 := by
    by_contra! h
    exact (key rO h.1 h.2).2 rfl
  have h3 : (rX : ℕ) ≠ rO := fun e => hne (Fin.ext e)
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

/-- **Stabilizations.** The diagrams that arise from `G` by an official stabilization are those that
arise by splitting some row of `G` and inserting a new column at some place. -/
theorem isStabilization_iff_exists_isSplitAt (G : Diagram n) (D : Diagram n.succ) :
    G.IsStabilization D ↔ ∃ j rO rX q, G.IsSplitAt j rO rX q D :=
  ⟨fun ⟨j, q, rO, rX, _, h⟩ => ⟨j, rO, rX, q, h⟩,
    fun ⟨j, rO, rX, q, h⟩ => ⟨j, q, rO, rX, rows_of_isSplitAt h, h⟩⟩

/-- **Splitting a column.** `G'` arises from `G` by splitting a column and inserting a new row
exactly when the transpose of `G'` arises from the transpose of `G` by an official stabilization. -/
theorem isStabilization_transpose_iff (G : Diagram n) (G' : Diagram n.succ) :
    G.transpose.IsStabilization G'.transpose ↔ ∃ c q cO cX, G.IsColSplit G' c q cO cX := by
  have key (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n.succ)) (f : Fin n → Fin n.succ)
      (q : Fin n.succ) :
      (∀ i, τ⁻¹ (q.succAbove i) = f (σ⁻¹ i)) ↔ ∀ a, τ (f a) = q.succAbove (σ a) := by
    refine ⟨fun h a => ?_, fun h i => ?_⟩
    · have h' := h (σ a)
      rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h'
      exact h'.symm
    · rw [Equiv.Perm.inv_eq_iff_eq, h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  refine exists_congr fun c => exists_congr fun q => exists_congr fun cO => exists_congr fun cX =>
    and_congr Iff.rfl (and_congr (key _ _ _ _) (and_congr (key _ _ _ _) (and_congr ?_ ?_)))
  · exact Equiv.Perm.inv_eq_iff_eq.trans eq_comm
  · exact Equiv.Perm.inv_eq_iff_eq.trans eq_comm

end Published3.Links.GridMoves
