import Canon.Lemmas.KhovanovRozansky.CohomologyRingGrading
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# A basis of the tensor powers of `ℚ[X]/(Xⁿ)`

The `k`-th tensor power of the algebra `ℚ[X]/(Xⁿ)` has the basis of the pure tensors
`X^{a₁} ⊗ ⋯ ⊗ X^{a_k}` with all exponents below `n`, and the tensors of homogeneous elements
whose degrees satisfy a condition span the same subspace as the tensors of powers of `X` whose
degrees satisfy it.
-/

open scoped TensorProduct

namespace KhovanovRozansky

/-- The tensor powers of `ℚ[X]/(Xⁿ)` have the basis of the pure tensors of powers of `X` with
exponents below `n`. -/
theorem exists_basis_tensorPower_cohomologyRing (n k : ℕ) :
    ∃ b : Module.Basis (Fin k → Fin n) ℚ
        (⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ))),
      ∀ a, b a = PiTensorProduct.tprod ℚ fun i => CohomologyRing.X n ^ (a i : ℕ) := by
  refine ⟨Basis.piTensorProduct fun _ => CohomologyRing.powBasis n, fun a => ?_⟩
  rw [Basis.piTensorProduct_apply]
  congr 1
  funext i
  exact CohomologyRing.powBasis_apply n (a i)

/-- In a tensor power of `ℚ[X]/(Xⁿ)`, the tensors of homogeneous elements whose degrees satisfy a
condition span the same subspace as the tensors of powers of `X` whose degrees, twice the
exponents, satisfy it. -/
theorem CohomologyRing.span_tprod_eq_span_tprod_X_pow (n k : ℕ) (P : (Fin k → ℤ) → Prop) :
    Submodule.span ℚ {t : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ)) |
        ∃ (d : Fin k → ℤ) (x : Fin k → AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ)),
          (∀ i, x i ∈ (CohomologyRing n).2.1.1 (d i)) ∧ P d ∧ t = PiTensorProduct.tprod ℚ x}
      = Submodule.span ℚ {t | ∃ a : Fin k → ℕ, P (fun i => 2 * (a i : ℤ)) ∧
          t = PiTensorProduct.tprod ℚ fun i => CohomologyRing.X n ^ a i} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨d, x, hx, hP, rfl⟩
    by_cases h0 : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [(PiTensorProduct.tprod ℚ).map_coord_zero i hi]
      exact Submodule.zero_mem _
    · have key : ∀ i, ∃ (c : ℚ) (a : ℕ), 2 * (a : ℤ) = d i ∧ x i = c • CohomologyRing.X n ^ a :=
        fun i => (CohomologyRing.eq_smul_X_pow_or_eq_zero (hx i)).resolve_right
          fun h => h0 ⟨i, h⟩
      choose c a ha hxa using key
      have hd : d = fun i => 2 * (a i : ℤ) := funext fun i => (ha i).symm
      rw [funext hxa, MultilinearMap.map_smul_univ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, hd ▸ hP, rfl⟩)
  · rintro _ ⟨a, hP, rfl⟩
    exact Submodule.subset_span ⟨fun i => 2 * (a i : ℤ), fun i => CohomologyRing.X n ^ a i,
      fun i => CohomologyRing.X_pow_mem n (a i), hP, rfl⟩

end KhovanovRozansky
