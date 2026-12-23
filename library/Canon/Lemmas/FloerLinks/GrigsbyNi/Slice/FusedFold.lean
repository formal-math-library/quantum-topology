/-
The circles of the fused grid as gathered circles of the designed grid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisGrid
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FoldWeight
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedGrid

/-!
# The fused grid gathers the first columns and the last rows

The left ends of the closing arcs are the first columns of the designed grid and their top rows
the last rows, so the fused grid gathers the first `n` columns into the first and the last `n`
rows into the last.

## Main results

* `Grid.BraidGrid.val_keptCol`, `Grid.BraidGrid.val_keptRow`.
* `Grid.BraidGrid.fusedWeight_eq_foldWeight`.
-/

open Finset Function Dowlin

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

variable {n : ℕ} (hn : 0 < n) (hnm : n ≤ m)

include hn hnm

/-- The kept columns: the first, and all from the column `n` on. -/
theorem val_keptCol (i : Fin (size w - n + 1)) :
    (keptCol w hn hnm i : ℕ) = if (i : ℕ) = 0 then 0 else (i : ℕ) + (n - 1) := by
  have hs : n ≤ size w := by unfold size; omega
  let F : Fin (size w - n + 1) → Fin (size w) := fun i =>
    ⟨if (i : ℕ) = 0 then 0 else (i : ℕ) + (n - 1), by split_ifs <;> omega⟩
  have hF : StrictMono F := fun a b h => by
    simp only [F, Fin.lt_def] at h ⊢
    split_ifs <;> omega
  have hmem : ∀ i, F i ∈ keptCols w n := fun i => by
    obtain ⟨c, hc⟩ := (colIdx w).surjective (F i)
    rw [← hc]
    have hr := (mem_range_keptCol w hn hnm (c := c)).2 fun k hk => by
      have h := colIdx_left_val w k
      rw [← hk, hc] at h
      simp only [F] at h
      split_ifs at h <;> omega
    rw [keptCol, range_orderEmbOfFin, mem_coe] at hr
    exact hr
  have h := orderEmbOfFin_unique (card_keptCols w hn hnm) hmem hF
  exact (congrArg Fin.val (congrFun h i)).symm

/-- The kept rows: all up to the row that is to be the last. -/
theorem val_keptRow (i : Fin (size w - n + 1)) : (keptRow w hn hnm i : ℕ) = i := by
  have hs : n ≤ size w := by unfold size; omega
  let F : Fin (size w - n + 1) → Fin (size w) := fun i => ⟨i, by omega⟩
  have hF : StrictMono F := fun a b h => h
  have hmem : ∀ i, F i ∈ keptRows w n := fun i => by
    obtain ⟨c, hc⟩ := (rowIdx w).surjective (F i)
    rw [← hc]
    have hr := (mem_range_keptRow w hn hnm (x := c)).2 fun k hk => by
      have h := rowIdx_top_val w k
      rw [← hk, hc] at h
      simp only [F] at h
      omega
    rw [keptRow, range_orderEmbOfFin, mem_coe] at hr
    exact hr
  have h := orderEmbOfFin_unique (card_keptRows w hn hnm) hmem hF
  exact (congrArg Fin.val (congrFun h i)).symm

/-- A column goes to the first one or moves down by `n - 1`. -/
theorem fuseIndex_keptCol :
    fuseIndex (keptCol w hn hnm) = colFold (Nat.succ_pos _) (n - 1) := by
  funext x
  have hs : n ≤ size w := by unfold size; omega
  have h0 : keptCol w hn hnm 0 ≤ x := by
    rw [Fin.le_def, val_keptCol, if_pos (Fin.val_zero _)]
    exact Nat.zero_le _
  have key := fun j => le_iff_le_fuseIndex (keptCol w hn hnm) h0 j
  set f := colFold (Nat.succ_pos (size w - n)) (n - 1) x with hf
  refine le_antisymm ?_ ((key f).1 ?_)
  · have h := (key (fuseIndex (keptCol w hn hnm) x)).2 le_rfl
    rw [Fin.le_def, val_keptCol] at h
    rw [Fin.le_def, hf, val_colFold]
    have := (fuseIndex (keptCol w hn hnm) x).isLt
    split_ifs at h <;> omega
  · rw [Fin.le_def, val_keptCol, hf, val_colFold]
    split_ifs <;> omega

/-- A row stays or goes to the last one. -/
theorem fuseIndex_keptRow : fuseIndex (keptRow w hn hnm) = rowFold (Nat.succ_pos _) := by
  funext x
  have hs : n ≤ size w := by unfold size; omega
  have h0 : keptRow w hn hnm 0 ≤ x := by
    rw [Fin.le_def, val_keptRow]
    exact Nat.zero_le _
  have key := fun j => le_iff_le_fuseIndex (keptRow w hn hnm) h0 j
  refine le_antisymm ?_ ((key _).1 ?_)
  · have h := (key (fuseIndex (keptRow w hn hnm) x)).2 le_rfl
    rw [Fin.le_def, val_keptRow] at h
    rw [Fin.le_def, val_rowFold]
    have := (fuseIndex (keptRow w hn hnm) x).isLt
    omega
  · rw [Fin.le_def, val_keptRow, val_rowFold]
    omega

/-- The weights of the fused grid are gathered. -/
theorem fusedWeight_eq_foldWeight : fusedWeight w hn hnm =
    foldWeight (colFold (Nat.succ_pos _) (n - 1)) (rowFold (Nat.succ_pos _))
      (cutHom w n ∘ outsideWeight w ℚ) := by
  rw [← fuseIndex_keptCol w hn hnm, ← fuseIndex_keptRow w hn hnm]
  rfl

end Grid.BraidGrid
