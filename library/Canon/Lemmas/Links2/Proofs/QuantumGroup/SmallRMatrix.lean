import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient

/-!
# The universal R-matrix of the small quantum group of `sl₂`

The quotient `UqSl2.SmallU ζ ℓ` of `U_ζ(sl₂)` carries the universal R-matrix `UqSl2.rMatrix`, a sum
of multiples of `K ^ i E ^ n ⊗ K ^ j F ^ n`.  The official R-matrix of the small quantum group is a
sum of multiples of `F ^ n K ^ i ⊗ E ^ n K ^ j`.  Every universal R-matrix has a companion, the
inverse of its flip, and these two R-matrices are companions of each other.

* `rMatrix_eq_inverse_comm`: the official R-matrix in terms of the other one.
* `map_rMatrix_eq_inverse_comm`: the other R-matrix in terms of the official one.
-/

noncomputable section

open TensorProduct

namespace Published2.Links.SmallRMatrix

open QuantumGroup.SmallSlTwo (ofQuotient rMatrix rMatrix_mul_comm)

universe u

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- **The official R-matrix** of the small quantum group is the inverse of the flip of the R-matrix
of the quotient of `U_ζ(sl₂)`, for every odd `ℓ` and every primitive `ℓ`-th root of unity `ζ`. -/
theorem rMatrix_eq_inverse_comm :
    rMatrix ζ ℓ = Ring.inverse (TensorProduct.comm k _ _
      (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ))) :=
  (Ring.inverse_unit ⟨_, _, (rMatrix_mul_comm ζ ℓ).2, (rMatrix_mul_comm ζ ℓ).1⟩).symm

/-- **The R-matrix of the quotient of `U_ζ(sl₂)`** is the inverse of the flip of the official
R-matrix, for every odd `ℓ` and every primitive `ℓ`-th root of unity `ζ`. -/
theorem map_rMatrix_eq_inverse_comm :
    Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ) =
      Ring.inverse (TensorProduct.comm k _ _ (rMatrix ζ ℓ)) := by
  have h := rMatrix_mul_comm ζ ℓ
  set S := Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ)
  have h1 : TensorProduct.comm k _ _ (rMatrix ζ ℓ) * S = 1 := by
    have h' := congrArg (Algebra.TensorProduct.comm k _ _) h.1
    rw [map_mul, map_one] at h'
    exact (congrArg _ (TensorProduct.comm_comm (R := k) (x := S))).symm.trans h'
  have h2 : S * TensorProduct.comm k _ _ (rMatrix ζ ℓ) = 1 := by
    have h' := congrArg (Algebra.TensorProduct.comm k _ _) h.2
    rw [map_mul, map_one] at h'
    exact (congrArg (· * _) (TensorProduct.comm_comm (R := k) (x := S))).symm.trans h'
  exact (Ring.inverse_unit ⟨_, _, h1, h2⟩).symm

end Published2.Links.SmallRMatrix
