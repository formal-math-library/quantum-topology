/-
The count of all empty rectangles with their two-chains.
-/
import Canon.Lemmas.Grid.ConnectedSum.Domain
import Canon.Lemmas.Grid.Juxt
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The matrix of empty rectangles

Over the group algebra of the two-chains over the field with two elements the matrix of all empty
rectangles, each counted with its two-chain, squares to the sum of the thin annuli.

## Main definitions

* `Grid.CellRing`, `Grid.cellMatrix`, `Grid.annulusSum`.

## Main results

* `Grid.cellMatrix_mul_self`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset AddMonoidAlgebra

namespace Grid

/-- The group algebra of the two-chains on a grid over the field with two elements. -/
abbrev CellRing (n : ℕ) : Type :=
  AddMonoidAlgebra (ZMod 2) (Fin n × Fin n → ℤ)

variable {n : ℕ}

/-- The empty rectangles from one state to another, with their two-chains. -/
noncomputable def cellMatrix (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) (CellRing n) :=
  Matrix.of fun x y => ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
    if r.tgt = y then AddMonoidAlgebra.single r.rect.chain 1 else 0

/-- The sum of the thin annuli. -/
noncomputable def annulusSum (n : ℕ) : CellRing n :=
  ∑ i : Fin n, (AddMonoidAlgebra.single (hAnnulus i (finRotate n i)) 1 +
    AddMonoidAlgebra.single (vAnnulus i (finRotate n i)) 1)

/-- The ring has characteristic two. -/
theorem cellRing_add_self (f : CellRing n) : f + f = 0 :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => by
    simp [CharTwo.add_self_eq_zero])

/-- **The square of the matrix of rectangles is the sum of the thin annuli.** -/
theorem cellMatrix_mul_self : cellMatrix n * cellMatrix n = annulusSum n • 1 := by
  ext x z : 1
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp only [cellMatrix, Matrix.of_apply]
  simp only [Finset.sum_mul, ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
  have h : ∀ r₁ : EmptyRectB n, (∑ y, ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = y),
      if r₁.tgt = y then AddMonoidAlgebra.single r₁.rect.chain (1 : ZMod 2) *
        (if r₂.tgt = z then AddMonoidAlgebra.single r₂.rect.chain 1 else 0)
      else 0) = ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        if r₂.tgt = z then AddMonoidAlgebra.single (juxt r₁ r₂) (1 : ZMod 2) else 0 := fun r₁ => by
    rw [Fintype.sum_eq_single r₁.tgt fun y hy => Finset.sum_eq_zero fun r _ => if_neg hy.symm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [if_pos rfl, mul_ite, mul_zero, AddMonoidAlgebra.single_mul_single, mul_one]
    rfl
  simp only [h]
  rw [sum_juxt_of_add_self cellRing_add_self
    (fun D w => if w = z then AddMonoidAlgebra.single D (1 : ZMod 2) else 0) x]
  split_ifs with hxz
  · rfl
  · simp

/-- The rectangles behind an entry. -/
theorem exists_of_mem_support_cellMatrix {x y : Equiv.Perm (Fin n)} {D : Fin n × Fin n → ℤ}
    (h : D ∈ (cellMatrix n x y).coeff.support) :
    ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = D := by
  classical
  rw [cellMatrix, Matrix.of_apply, AddMonoidAlgebra.coeff_sum] at h
  obtain ⟨r, hr, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
  split_ifs at h with hy
  · refine ⟨r, (mem_filter.1 hr).2, hy, ?_⟩
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm
  · simp at h

end Grid
