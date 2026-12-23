import Canon.Lemmas.Grid.Concordance.Saddle
import Canon.Lemmas.Grid.Concordance.SplitUnknot
import Canon.Published3.Grid.Birth
import Canon.Published3.Grid.NorthwestState
import Canon.Published3.Grid.Saddle
import Canon.Published3.Grid.Symmetry

/-!
# Births and merges of grid diagrams

The proofs about the concordance of knots use a grid state, merges of two components and births of
unknots on grid diagrams.  The official ones are the same.

## Main results

* `Published3.Links.GridConcordance.topState_eq`: the state at the upper left corners of the `O`s.
* `Published3.Links.GridConcordance.isSwitch_iff`: the merges.
* `Published3.Links.GridConcordance.splitUnknot_true`,
  `Published3.Links.GridConcordance.splitUnknot_false`: the births.
-/

namespace Published3.Links.GridConcordance

open Equiv Published3.Grid

variable {n : ℕ}

/-- The states at the upper left corners of the squares with an `O` agree. -/
theorem topState_eq (G : Grid.Diagram n) : G.topState = northwestState G := rfl

/-- **The merges agree.** -/
theorem isSwitch_iff (G G' : Grid.Diagram n) : G.IsSwitch G' ↔ IsMerge G G' := by
  unfold Grid.Diagram.IsSwitch IsMerge IsSaddle
  rw [and_assoc, eq_comm (a := Fintype.card G.Component)]
  refine and_congr_right fun _ => and_congr_left fun _ =>
    exists_congr fun i => exists_congr fun j => ?_
  rw [← and_assoc, Fin.lt_def]
  exact and_congr_left fun _ => by omega

/-- Away from `p`, the numbers are the same before and after the number `p` is doubled. -/
theorem succ_succAbove_succAbove (p : Fin (n + 1)) (i : Fin n) :
    p.succ.succAbove (p.succAbove i) = p.castSucc.succAbove (p.succAbove i) := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

/-- Two new columns and two new rows inserted one after the other are the two that are inserted at
once; the two new points stand on the rising or on the falling diagonal. -/
theorem insertPoint_insertPoint (p q : Fin (n + 1)) (σ : Perm (Fin n)) :
    Grid.insertPoint p.succ q.succ (Grid.insertPoint p q σ) = insertTwo p q σ ∧
      Grid.insertPoint p.succ q.castSucc (Grid.insertPoint p q σ) =
        swap q.castSucc q.succ * insertTwo p q σ := by
  have h : insertTwo p q σ =
      Grid.insertPoint p.castSucc q.castSucc (Grid.insertPoint p q σ) := by
    ext i
    simp only [insertTwo, removeTwo, Grid.insertPoint, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.optionCongr_apply]
    cases finSuccEquiv' p.castSucc i <;> rfl
  have h₁ : insertTwo p q σ p.succ = q.succ := by
    rw [h, ← Fin.succAbove_castSucc_self, Grid.insertPoint_apply_succAbove,
      Grid.insertPoint_apply_self, Fin.succAbove_castSucc_self]
  have h₂ : insertTwo p q σ p.castSucc = q.castSucc := by
    rw [h, Grid.insertPoint_apply_self]
  have h₃ : ∀ i, insertTwo p q σ (p.castSucc.succAbove (p.succAbove i)) =
      q.castSucc.succAbove (q.succAbove (σ i)) := fun i => by
    rw [h, Grid.insertPoint_apply_succAbove, Grid.insertPoint_apply_succAbove]
  constructor <;> refine Equiv.ext fun i => ?_
  · rcases eq_or_ne i p.succ with rfl | hi
    · rw [Grid.insertPoint_apply_self, h₁]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Grid.insertPoint_apply_succAbove]
    rcases eq_or_ne i p with rfl | hi'
    · rw [Grid.insertPoint_apply_self, Fin.succAbove_succ_self, Fin.succAbove_succ_self, h₂]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi'
    rw [Grid.insertPoint_apply_succAbove, succ_succAbove_succAbove, succ_succAbove_succAbove, h₃]
  · rw [Perm.mul_apply]
    rcases eq_or_ne i p.succ with rfl | hi
    · rw [Grid.insertPoint_apply_self, h₁, swap_apply_right]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Grid.insertPoint_apply_succAbove]
    rcases eq_or_ne i p with rfl | hi'
    · rw [Grid.insertPoint_apply_self, Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, h₂,
        swap_apply_left]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi'
    rw [Grid.insertPoint_apply_succAbove, succ_succAbove_succAbove, h₃,
      swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)]
    rw [← succ_succAbove_succAbove]
    exact Fin.succAbove_ne _ _

/-- **The births agree** when the new `O`s stand on the rising diagonal. -/
theorem splitUnknot_true (G : Grid.Diagram n) (p q : Fin (n + 1)) :
    G.splitUnknot p q true = birth G p q :=
  Grid.Diagram.ext (insertPoint_insertPoint p q G.O).1 (insertPoint_insertPoint p q G.X).2

/-- When the new `O`s stand on the falling diagonal, the birth is the official one with the roles
of `O` and `X` exchanged. -/
theorem splitUnknot_false (G : Grid.Diagram n) (p q : Fin (n + 1)) :
    G.splitUnknot p q false = exchange (birth (exchange G) p q) :=
  Grid.Diagram.ext (insertPoint_insertPoint p q G.O).2 (insertPoint_insertPoint p q G.X).1

end Published3.Links.GridConcordance
