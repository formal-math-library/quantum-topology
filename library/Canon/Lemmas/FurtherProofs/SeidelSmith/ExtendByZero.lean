import Canon.Lemmas.FurtherProofs.SeidelSmith.DoubleLocus

/-!
# The double eigenvalue zero

The embedding of the slice as the matrices with two-dimensional kernel multiplies the polynomials of
`2 × 2` matrices by `x`.  It carries the fibres to the double loci with double eigenvalue zero.

## Main results

* `FurtherProofs.SeidelSmith.blockPolynomial_extendByZero`
* `FurtherProofs.SeidelSmith.image_extendByZero_fibre`
-/

open Matrix Polynomial SymplecticKhovanov

variable {n : ℕ}

namespace FurtherProofs.SeidelSmith

/-- Extension by zero multiplies the polynomial of matrices by `x`. -/
theorem blockPolynomial_extendByZero (y : Slice n) (a b : Fin 2) :
    blockPolynomial (extendByZero n y) a b = X * blockPolynomial y a b := by
  have h : tail (extendByZero n y) a b = X * tail y a b := by
    change (∑ i : Fin (n + 1), monomial (n + 1 - 1 - i) ((extendByZero n y).1 (i, a, b)) : ℂ[X]) =
      X * ∑ i : Fin n, monomial (n - 1 - i) (y.1 (i, a, b))
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    simp only [extendByZero, Fin.val_castSucc, Fin.val_last, lt_irrefl, dite_false, map_zero,
      add_zero, Fin.is_lt, dite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [X_mul_monomial, show n + 1 - 1 - i.val = n - 1 - i.val + 1 by omega]
  rw [blockPolynomial, blockPolynomial, Matrix.sub_apply, Matrix.sub_apply, h, mul_sub,
    Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · rw [pow_succ']
  · rw [mul_zero]

/-- **The fibres are embedded as the double loci** with double eigenvalue zero. -/
theorem image_extendByZero_fibre {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0) :
    extendByZero n '' fibre n μ = doubleLocus n 0 μ := by
  ext y
  rw [mem_doubleLocus_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨blockPolynomial z, isMonicOfDegree_blockPolynomial z,
      fun a b => by rw [blockPolynomial_extendByZero, C_0, sub_zero], (mem_fibre_iff hμ z).1 hz⟩
  · rintro ⟨Q, -, hyQ, hdet⟩
    -- the last block vanishes
    have hlast : ∀ a b, y.1 (Fin.last n, a, b) = 0 := fun a b => by
      have h := congrArg (coeff · 0) (hyQ a b)
      rw [← coeff_tail, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self]
      simpa [blockPolynomial, Matrix.diagonal_apply, apply_ite (coeff · 0)] using h
    let z : Slice n := ⟨WithLp.toLp 2 fun p => y.1 (p.1.castSucc, p.2.1, p.2.2),
      fun i hi => y.2 i.castSucc hi⟩
    have hz : extendByZero n z = y := Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => by
      induction i using Fin.lastCases with
      | last => simp [extendByZero, hlast]
      | cast i => simp [extendByZero, z])
    have hQ : Q = blockPolynomial z := by
      ext1 a b
      have h := hyQ a b
      rw [← hz, blockPolynomial_extendByZero, C_0, sub_zero] at h
      exact (mul_left_cancel₀ X_ne_zero h).symm
    exact ⟨z, (mem_fibre_iff hμ z).2 (hQ ▸ hdet), hz⟩

end FurtherProofs.SeidelSmith
