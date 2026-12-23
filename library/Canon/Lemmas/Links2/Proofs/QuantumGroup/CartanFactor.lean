/-
The Cartan factor of the R-matrix of the small quantum group of `sl₂`.
-/
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient

/-!
# The Cartan factor of the R-matrix of `u_ζ(sl₂)`

The official R-matrix `QuantumGroup.SmallSlTwo.rMatrix` of the small quantum group is a product
`Θ D`, where `Θ` is a sum of multiples of `F ^ m ⊗ E ^ m` and `D` is a sum of multiples of
`K ^ i ⊗ K ^ j`.  The element `UqSl2.cartanRInv` of the proofs, a sum over the projections to the
eigenspaces of `K`, is the factor `D`.

## Main statements

* `Published2.Links.SmallRMatrix.rMatrix_eq_mul_cartanRInv`
-/

noncomputable section

open QuantumGroup.SmallSlTwo (E F ofQuotient rMatrix)
open scoped TensorProduct

namespace Published2.Links.SmallRMatrix

/-- **The Cartan factor** of the official R-matrix `Θ D` of the small quantum group is
`UqSl2.cartanRInv`, for every odd `ℓ` and every primitive `ℓ`-th root of unity `ζ`. -/
theorem rMatrix_eq_mul_cartanRInv {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)]
    [Fact (IsPrimitiveRoot (ζ : k) ℓ)] :
    rMatrix ζ ℓ = (∑ m ∈ Finset.range ℓ,
        (((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * QuantumGroup.qFactorial ζ m)) •
          ((F ζ ℓ ^ m) ⊗ₜ[k] (E ζ ℓ ^ m))) *
      Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.cartanRInv ζ ℓ) := by
  have := QuantumGroup.SmallSlTwo.isSmallRoot (k := k) ζ ℓ
  rw [UqSl2.cartanInv_eq_sum, rMatrix]
  simp [map_sum, QuantumGroup.SmallSlTwo.quotientGen, pow_mul, mul_assoc]

end Published2.Links.SmallRMatrix
