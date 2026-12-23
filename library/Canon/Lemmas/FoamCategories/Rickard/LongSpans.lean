/-
The longest crossing of a block spans the unit with dots on all strands but one.
-/
import Canon.Lemmas.KLR.NilHeckeFactorial
import Canon.Lemmas.KLR.NilHeckeBothEnds
import Mathlib.Algebra.Ring.Subring.MulOpposite

/-!
# The longest crossing spans the unit with dots on all strands but one

In a ring with elements that satisfy the relations of the nilHecke ring on `n + 1` strands, the
unit is a sum of products `y * L * z`, with `L` the longest crossing and `z` a polynomial in the
dots of the first `n` strands (`KLRAlgebra.IsNilHecke.one_mem_closure_mul_long_mul_dots`); the
same holds with the two sides exchanged
(`KLRAlgebra.IsNilHecke.one_mem_closure_dots_mul_long_mul`). So a crossing of all the strands
can be cancelled against anything that the dots of all strands but one pass.
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A} {N : ℕ}

/-- An elementary symmetric polynomial in dots lies in every subring that has these dots. -/
theorem nilElemCo_mem_subring (S : Subring A) {n : ℕ} (hS : ∀ r < n, X r ∈ S) (s : ℕ) :
    nilElemCo X n s ∈ S := by
  induction n generalizing s with
  | zero => rcases s with _ | s <;> simp [nilElemCo, S.one_mem, S.zero_mem]
  | succ n ih =>
    have ih' := fun s => ih (fun r hr => hS r (by omega)) s
    rcases s with _ | s
    · rw [nilElemCo_succ_zero]
      exact S.mul_mem (ih' 0) (hS n (by omega))
    · rw [nilElemCo_succ_succ]
      exact S.add_mem (ih' s) (S.mul_mem (ih' (s + 1)) (hS n (by omega)))

namespace IsNilHecke

/-- The unit is a sum of products of any element, the longest crossing of `n + 1` strands and
an element of a subring with the dots of the first `n`. -/
theorem one_mem_closure_mul_long_mul_dots (h : IsNilHecke X T N) {n : ℕ} (hn : n + 1 ≤ N)
    (S : Subring A) (hS : ∀ r < n, X r ∈ S) :
    (1 : A) ∈ AddSubgroup.closure {x | ∃ y, ∃ z ∈ S, x = y * nilLong T (n + 1) * z} := by
  induction n with
  | zero =>
    exact AddSubgroup.subset_closure ⟨1, 1, S.one_mem, by simp [nilLong, nilCyc]⟩
  | succ n ih =>
    refine (AddSubgroup.closure_le _).2 ?_ (ih (by omega) fun r hr => hS r (by omega))
    rintro x ⟨y, z, hz, rfl⟩
    rw [← h.sum_pow_mul_nilLong_mul_nilElemCo hn, Finset.mul_sum, Finset.sum_mul]
    refine sum_mem fun s _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    refine zsmul_mem (AddSubgroup.subset_closure ?_) _
    refine ⟨y * X (n + 1) ^ s, nilElemCo X (n + 1) s * z, S.mul_mem ?_ hz, ?_⟩
    · exact nilElemCo_mem_subring S hS s
    · simp only [mul_assoc]

/-- The unit is a sum of products of an element of a subring with the dots of the first `n`
strands, the longest crossing of `n + 1` strands and any element. -/
theorem one_mem_closure_dots_mul_long_mul {n : ℕ} (h : IsNilHecke X T (n + 1))
    (S : Subring A) (hS : ∀ r < n, X r ∈ S) :
    (1 : A) ∈ AddSubgroup.closure {x | ∃ y ∈ S, ∃ z, x = y * nilLong T (n + 1) * z} := by
  have h1 := h.op.one_mem_closure_mul_long_mul_dots le_rfl S.op fun r hr =>
    Subring.mem_op.2 (hS r hr)
  rw [← h.map_nilLong_of_antiHom MulOpposite.op MulOpposite.op_mul MulOpposite.op_one] at h1
  have h2 : (AddSubgroup.closure {x : Aᵐᵒᵖ | ∃ y, ∃ z ∈ S.op,
      x = y * MulOpposite.op (nilLong T (n + 1)) * z}).map
        (MulOpposite.opAddEquiv (α := A)).symm.toAddMonoidHom ≤
      AddSubgroup.closure {x | ∃ y ∈ S, ∃ z, x = y * nilLong T (n + 1) * z} := by
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono ?_
    rintro x ⟨_, ⟨y, z, hz, rfl⟩, rfl⟩
    exact ⟨z.unop, hz, y.unop, by simp [mul_assoc]⟩
  exact h2 ⟨1, h1, by simp⟩

end IsNilHecke

end KLRAlgebra
