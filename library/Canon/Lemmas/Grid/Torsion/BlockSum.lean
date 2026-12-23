/-
The sum of two grid diagrams at squares marked `X`.
-/
import Canon.Grid.Diagram
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The block sum of two grid diagrams

Let `G₁` be a grid diagram of size `o + 1` with an `X` in the top right square and `G₂` one of
size `k + 1` with `X`s in the bottom left and top right squares and an `O` in the bottom right
square.  The block sum puts `G₂` in place of the top right square of `G₁`: it has size
`o + 1 + k`, the `O` in the bottom right square of `G₂` is left out, the `X` in the top right
square of `G₁` as well, and the last column of `G₁` becomes the last column of the block.

## Main definitions

* `Grid.Diagram.IsBlockLeft`, `Grid.Diagram.IsBlockRight`: the two normal forms.
* `Grid.Diagram.blockPerm`: a permutation of each part, placed in the parts.
* `Grid.Diagram.blockSum`: the diagram.
-/

open Fin

namespace Grid

namespace Diagram

variable {o k : ℕ}

/-- The diagram has an `X` in the top right square. -/
def IsBlockLeft (G : Diagram (o + 1)) : Prop :=
  G.X (last o) = last o

/-- The diagram has `X`s in the bottom left and top right squares and an `O` in the bottom right
square. -/
def IsBlockRight (G : Diagram (k + 1)) : Prop :=
  G.X 0 = 0 ∧ G.X (last k) = last k ∧ G.O (last k) = 0

/-- The permutation of the first `o + 1` indices by `x` and of the last `k` by `y`. -/
def blockPerm (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (o + 1 + k)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr x y)

@[simp]
theorem blockPerm_castAdd (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k))
    (i : Fin (o + 1)) : blockPerm x y (castAdd k i) = castAdd k (x i) := by
  simp [blockPerm, Equiv.permCongr_apply]

@[simp]
theorem blockPerm_natAdd (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) (j : Fin k) :
    blockPerm x y (natAdd (o + 1) j) = natAdd (o + 1) (y j) := by
  simp [blockPerm, Equiv.permCongr_apply]

/-- The last of the `o + 1 + k` indices. -/
def blockTop (o k : ℕ) : Fin (o + 1 + k) :=
  ⟨o + k, by omega⟩

@[simp]
theorem val_blockTop : (blockTop o k : ℕ) = o + k :=
  rfl

theorem castAdd_lt_natAdd (i : Fin (o + 1)) (j : Fin k) :
    castAdd k i < natAdd (o + 1) j := by
  simp only [lt_def, val_castAdd, val_natAdd]
  omega

/-- A permutation of `Fin (k + 1)` that fixes `0`, on the other indices. -/
def tailPerm (y : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin k) :=
  (Equiv.Perm.decomposeFin y).2

theorem succ_tailPerm (y : Equiv.Perm (Fin (k + 1))) (hy : y 0 = 0) (j : Fin k) :
    (tailPerm y j).succ = y j.succ := by
  obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective y
  rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hy
  subst hy
  rw [tailPerm, Equiv.apply_symm_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp

theorem IsBlockRight.k_ne_zero {G₂ : Diagram (k + 1)} (h₂ : G₂.IsBlockRight) : k ≠ 0 := by
  rintro rfl
  exact G₂.O_ne_X (last 0) (h₂.2.2.trans h₂.1.symm)

theorem IsBlockRight.O_mul_swap_zero {G₂ : Diagram (k + 1)} (h₂ : G₂.IsBlockRight) :
    (G₂.O * Equiv.swap 0 (last k)) 0 = 0 := by
  simp [h₂.2.2]

/-- The `O`s of the block sum. -/
def blockO (G₁ : Diagram (o + 1)) (G₂ : Diagram (k + 1)) : Equiv.Perm (Fin (o + 1 + k)) :=
  blockPerm G₁.O (tailPerm (G₂.O * Equiv.swap 0 (last k))) *
    Equiv.swap (castAdd k (last o)) (blockTop o k)

/-- The `X`s of the block sum. -/
def blockX (G₁ : Diagram (o + 1)) (G₂ : Diagram (k + 1)) : Equiv.Perm (Fin (o + 1 + k)) :=
  blockPerm G₁.X (tailPerm G₂.X)

/-- The last index is the last of the second part. -/
theorem blockTop_eq_natAdd {j : Fin k} (hj : (j : ℕ) + 1 = k) :
    blockTop o k = natAdd (o + 1) j := by
  ext
  simp only [val_blockTop, val_natAdd]
  omega

variable {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

theorem blockO_ne_blockX (h₂ : G₂.IsBlockRight) (i : Fin (o + 1 + k)) :
    blockO G₁ G₂ i ≠ blockX G₁ G₂ i := by
  have hX := h₂.1
  have hO := h₂.O_mul_swap_zero
  obtain ⟨l, hl⟩ : ∃ l : Fin k, (l : ℕ) + 1 = k :=
    ⟨⟨k - 1, by have := h₂.k_ne_zero; omega⟩, by have := h₂.k_ne_zero; simp only; omega⟩
  have hls : l.succ = last k := Fin.ext hl
  induction i using Fin.addCases with
  | left i =>
    by_cases hi : i = last o
    · subst hi
      rw [blockO, blockX, Equiv.Perm.mul_apply, Equiv.swap_apply_left, blockTop_eq_natAdd hl,
        blockPerm_natAdd, blockPerm_castAdd]
      exact (castAdd_lt_natAdd _ _).ne'
    · rw [blockO, blockX, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fun h => hi (castAdd_injective _ _ h))
        (by rw [blockTop_eq_natAdd hl]; exact (castAdd_lt_natAdd _ _).ne),
        blockPerm_castAdd, blockPerm_castAdd]
      exact fun h => G₁.O_ne_X i (castAdd_injective _ _ h)
  | right j =>
    by_cases hj : j = l
    · subst hj
      rw [blockO, blockX, Equiv.Perm.mul_apply, ← blockTop_eq_natAdd hl, Equiv.swap_apply_right,
        blockPerm_castAdd, blockTop_eq_natAdd hl, blockPerm_natAdd]
      exact (castAdd_lt_natAdd _ _).ne
    · rw [blockO, blockX, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (castAdd_lt_natAdd _ _).ne'
        (by rw [blockTop_eq_natAdd hl]; exact fun h => hj (natAdd_injective _ _ h)),
        blockPerm_natAdd, blockPerm_natAdd]
      intro h
      have h' := congrArg Fin.succ (natAdd_injective _ _ h)
      rw [succ_tailPerm _ hO, succ_tailPerm _ hX, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (succ_ne_zero _)
          (fun h => hj (succ_injective _ (h.trans hls.symm)))] at h'
      exact G₂.O_ne_X _ h'

/-- **The block sum** of two grid diagrams in normal form: the second in place of the top right
square of the first. -/
def blockSum (G₁ : Diagram (o + 1)) (h₂ : G₂.IsBlockRight) : Diagram (o + 1 + k) :=
  ⟨blockO G₁ G₂, blockX G₁ G₂, blockO_ne_blockX h₂⟩

end Diagram

end Grid
