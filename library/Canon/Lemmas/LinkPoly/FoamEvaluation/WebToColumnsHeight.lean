/-
The brick height of a word of column changes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColumnWord
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Int.Interval

/-!
# The brick height of a column word

The changes of a word are placed one above the other on the brick grid: the `k`-th change, counted
from `0`, of a column `i` is the horizontal side of height `2 k + ((i + 1) mod 2)`, so that the
brick `(i, j)` sees the state after the first `j + (i + 1) / 2` changes.  A function of the heights
that vanishes at the start, such as the residue modulo `N`, gives a height of finite support.

## Main definitions

* `GlFoam.ColumnWord.slot`: the number of changes below a brick.
* `GlFoam.ColumnWord.wordHeight`: the height on the bricks.

## Main results

* `GlFoam.ColumnWord.wordHeight_apply`: its values, for a word that returns to its start.
-/

namespace GlFoam.ColumnWord

/-- The number of changes of a word below the centre of a brick. -/
def slot (p : ℤ × ℤ) : ℕ :=
  (p.2 + (p.1 + 1) / 2).toNat

/-- The bricks of the changed columns above the first change and below the last. -/
noncomputable def wordSupport (w : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (w.map Prod.fst).toFinset.biUnion fun i =>
    (Finset.Icc (1 - (i + 1) / 2) (w.length - (i + 1) / 2)).image (Prod.mk i)

/-- The height on the bricks of a word from the state `h`, read through `f`. -/
noncomputable def wordHeight (f : ℤ → ℤ) (h : ℤ → ℤ) (w : List (ℤ × ℤ)) : ℤ × ℤ →₀ ℤ :=
  Finsupp.indicator (wordSupport w) fun p _ => f (endState h (w.take (slot p)) p.1)

/-- A column that no change of a word touches keeps its height. -/
theorem endState_apply_of_forall_ne {h : ℤ → ℤ} {w : List (ℤ × ℤ)} {k : ℤ}
    (hk : ∀ op ∈ w, op.1 ≠ k) : endState h w k = h k := by
  induction w generalizing h with
  | nil => rfl
  | cons op w ih =>
    rw [endState_cons, ih fun o ho => hk o (List.mem_cons_of_mem _ ho)]
    simp [step, (hk op List.mem_cons_self).symm]

/-- The values of the height of a word that returns to a start at which `f` vanishes. -/
theorem wordHeight_apply {f h : ℤ → ℤ} {w : List (ℤ × ℤ)} (hf : ∀ k, f (h k) = 0)
    (hw : endState h w = h) (p : ℤ × ℤ) :
    wordHeight f h w p = f (endState h (w.take (slot p)) p.1) := by
  by_cases hp : p ∈ wordSupport w
  · exact Finsupp.indicator_of_mem hp _
  rw [wordHeight, Finsupp.indicator_of_notMem hp]
  by_cases hi : p.1 ∈ w.map Prod.fst
  · have hj : p.2 < 1 - (p.1 + 1) / 2 ∨ (w.length : ℤ) - (p.1 + 1) / 2 < p.2 := by
      by_contra hj
      refine hp (Finset.mem_biUnion.2 ⟨p.1, List.mem_toFinset.2 hi,
        Finset.mem_image.2 ⟨p.2, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩⟩) <;> omega
    rcases hj with hj | hj
    · rw [show slot p = 0 by unfold slot; omega, List.take_zero]
      exact (hf _).symm
    · rw [List.take_of_length_le (by unfold slot; omega), hw]
      exact (hf _).symm
  · rw [endState_apply_of_forall_ne fun op ho he =>
      hi (List.mem_map.2 ⟨op, (List.take_subset _ _) ho, he⟩)]
    exact (hf _).symm

end GlFoam.ColumnWord
