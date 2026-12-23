import Canon.Lemmas.FurtherNotions.NilpotentSlice.JacobsonMorozov
import Canon.SymplecticKhovanov.Slice

/-!
# The slice of Seidel and Smith and its adjoint quotient

## Main results

* `SymplecticKhovanov.exists_sliceDirection_iff`: the slice is `n⁺ + ker (z ↦ z n⁻)`.
* `SymplecticKhovanov.slAdjointQuotient_eq_iff`: the adjoint quotient is the characteristic
  polynomial.
-/

open Polynomial FurtherNotions.NilpotentSlice

namespace SymplecticKhovanov

/-- **The slice of Seidel and Smith.**  Let `n⁺` be the nilpotent matrix with identity blocks above
the diagonal and `n⁻` the lowering matrix of its `sl₂`-triple.  The matrices of the slice are
`n⁺ + z` for the matrices `z` of trace zero with `z n⁻ = 0`. -/
theorem exists_sliceDirection_iff {n : ℕ} {M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ} :
    (∃ v : sliceDirection n, sliceMatrix v = M) ↔
      ∃ z, z.trace = 0 ∧ z * lowering n (Fin 2) = 0 ∧ M = shift n (Fin 2) + z := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨sliceMatrix v - shift n (Fin 2), ?_, ?_, (add_sub_cancel _ _).symm⟩
    · have h : (shift n (Fin 2)).trace = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [shift_apply]
      rw [Matrix.trace_sub, h, sub_zero]
      exact sliceMatrix_mem_sl v
    · ext p q
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases eq_or_ne r.1.val 0 with h | h
      · simp [lowering_apply, h]
      · simp [sliceMatrix, shift_apply, h]
  · rintro ⟨z, hz, hl, rfl⟩
    have h0 : ∀ p (q : Fin n × Fin 2), q.1.val ≠ 0 → z p q = 0 := fun p q hq => by
      have hj : q.1.val - 1 + 1 = q.1.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hq)
      have hn : q.1.val - 1 + 1 < n := hj.trans_lt q.1.2
      have h := mul_lowering_apply z p ⟨q.1.val - 1, Nat.lt_of_succ_lt hn⟩ q.2 hn
      rw [hl, show (⟨q.1.val - 1 + 1, hn⟩ : Fin n) = q.1 from Fin.ext hj] at h
      exact (mul_eq_zero.1 h.symm).resolve_right (coefficient_ne_zero hn)
    refine ⟨⟨WithLp.toLp 2 fun p => z (p.1, p.2.1) (⟨0, p.1.pos⟩, p.2.2), fun i hi => ?_⟩, ?_⟩
    · have h : (⟨0, i.pos⟩ : Fin n) = i := Fin.ext hi.symm
      rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_eq_single i, Fin.sum_univ_two] at hz
      · simpa [h] using hz
      · exact fun j _ hj =>
          Finset.sum_eq_zero fun a _ => h0 _ _ fun h' => hj (Fin.ext (h'.trans hi.symm))
      · exact fun h => (h (Finset.mem_univ i)).elim
    · ext p q
      rcases eq_or_ne q.1.val 0 with h | h
      · have hq : (⟨0, p.1.pos⟩, q.2) = q := Prod.ext (Fin.ext h.symm) rfl
        simp [sliceMatrix, shift_apply, h, hq]
      · simp [sliceMatrix, shift_apply, h, h0]

/-- **The adjoint quotient.**  It takes a matrix of trace zero to its characteristic polynomial, by
the coefficients that are not `1` or `0` for all these matrices. -/
theorem slAdjointQuotient_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : LieAlgebra.SpecialLinear.sl ι ℂ) (c : Fin (Fintype.card ι - 1) → ℂ) :
    slAdjointQuotient A = c ↔
      A.val.charpoly = X ^ Fintype.card ι + ∑ k, C (c k) * X ^ (k : ℕ) := by
  have h : A.val.charpoly =
      X ^ Fintype.card ι + ∑ k, C (slAdjointQuotient A k) * X ^ (k : ℕ) := by
    have h0 := A.val.charpoly_monic.as_sum
    rw [A.val.charpoly_natDegree_eq_dim] at h0
    refine h0.trans (congrArg (_ + ·) ?_)
    refine Eq.trans ?_ (Finset.sum_range fun k => C (A.val.charpoly.coeff k) * X ^ k)
    rcases isEmpty_or_nonempty ι with _ | _
    · simp
    · have ht : A.val.charpoly.coeff (Fintype.card ι - 1) = 0 :=
        neg_eq_zero.1 (A.val.trace_eq_neg_charpoly_coeff.symm.trans A.2)
      rw [← Nat.sub_add_cancel (Fintype.card_pos (α := ι)), Finset.sum_range_succ, ht, C_0,
        zero_mul, add_zero, Nat.add_sub_cancel]
  constructor
  · rintro rfl
    exact h
  · intro hc
    funext k
    have h' := congrArg (Polynomial.coeff · k) (add_left_cancel (h.symm.trans hc))
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h'
    simpa [Fin.val_inj] using h'

end SymplecticKhovanov
