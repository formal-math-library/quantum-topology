import Canon.KhovanovRozansky.TensorPowerGrading
import Canon.Lemmas.KhovanovRozansky.TensorPowerBasis

/-!
# The parts of the tensor powers of `ℚ[X]/(Xⁿ)` are spanned by tensors of powers of `X`

The part of degree `j` of the `k`-th tensor power of `ℚ[X]/(Xⁿ)` is the span of the tensors
`X^{a₁} ⊗ ⋯ ⊗ X^{a_k}` with `∑ (2 a_i + 1 - n) = j`.
-/

open scoped TensorProduct

namespace KhovanovRozansky

namespace CohomologyRing

/-- The part of degree `j` of the `k`-th tensor power of `ℚ[X]/(Xⁿ)` is the span of the tensors
`X^{a₁} ⊗ ⋯ ⊗ X^{a_k}` whose degrees `2 a_i + 1 - n` add up to `j`. -/
theorem tensorPowerHomogeneousSubmodule_eq_span (n k : ℕ) (j : ℤ) :
    tensorPowerHomogeneousSubmodule n k j
      = Submodule.span ℚ {t | ∃ a : Fin k → ℕ, ∑ i, (2 * (a i : ℤ) + 1 - n) = j ∧
          t = PiTensorProduct.tprod ℚ fun i => X n ^ a i} := by
  have h := span_tprod_eq_span_tprod_X_pow n k fun d => ∑ i, (d i - ((n : ℤ) - 1)) = j
  have e : ∀ a : Fin k → ℕ, ∑ i, (2 * (a i : ℤ) - ((n : ℤ) - 1)) = ∑ i, (2 * (a i : ℤ) + 1 - n) :=
    fun a => Finset.sum_congr rfl fun i _ => by ring
  simp only [e] at h
  exact h

end CohomologyRing

end KhovanovRozansky
