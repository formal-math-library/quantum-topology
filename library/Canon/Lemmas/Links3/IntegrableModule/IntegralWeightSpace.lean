/-
The weight spaces of the integral form of an integrable highest weight module.
-/
import Canon.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.Loop.Singular
import Canon.Lemmas.QuantumGroup.IntegrableFormStable
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence

/-!
# The weight spaces of the integral form of `V(λ)`

A vector of the integral form of `V(λ)` of weight `λ - ∑ j, ν j • α_j` is `Q • v_λ` for an element
`Q` of the integral form of the negative part of degree `ν`.

## Main results

* `QuantumGroup.IntegrableModule.mem_integralForm_and_mem_weightSpace_iff`.
* `QuantumGroup.LusztigAlgebraB.finite_canonicalBasis_inter_weightSpace`: the canonical basis has
  finitely many members of each weight.
-/

/-- The canonical basis of the negative part has finitely many members of each weight. -/
theorem QuantumGroup.LusztigAlgebraB.finite_canonicalBasis_inter_weightSpace {I : Type*}
    (C : CartanDatum I) (ν : I →₀ ℕ) :
    (canonicalBasis C ∩ (weightSpace C ν : Set (LusztigAlgebraB C))).Finite := by
  have := finiteDimensional_weightSpace C ν
  have hli := (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2.linearIndependent
  have h : LinearIndependent (RatFunc ℚ)
      fun b : ↥(canonicalBasis C ∩ (weightSpace C ν : Set (LusztigAlgebraB C))) =>
        (⟨b.1, b.2.2⟩ : weightSpace C ν) :=
    LinearIndependent.of_comp (Submodule.subtype _)
      (hli.comp (Set.inclusion Set.inter_subset_left) (Set.inclusion_injective _))
  exact h.finite_of_isNoetherian

namespace QuantumGroup.IntegrableModule

variable {I P : Type*} [AddCommGroup P] {C : CartanDatum I} (W : WeightLattice C P) (lam : P)
  (hlam : W.IsDominant lam)

/-- The vectors of weight `λ - ∑ j, ν j • α_j` in the integral form of `V(λ)` are the vectors
`Q • v_λ` with `Q` of degree `ν` in the integral form of the negative part. -/
theorem mem_integralForm_and_mem_weightSpace_iff (ν : I →₀ ℕ) (x : IntegrableModule W lam hlam) :
    (x ∈ integralForm W lam hlam ∧
      x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j))) ↔
      ∃ Q ∈ LusztigAlgebraB.integralForm C, Q ∈ LusztigAlgebraB.weightSpace C ν ∧
        x = Q • vector W lam hlam := by
  have := W.free
  constructor
  · rintro ⟨hx, hxν⟩
    have hxν' := (weightSpace_eq_of_free W lam hlam ν).le hxν
    obtain ⟨Q, hQ, rfl⟩ :=
      RootForm.exists_smul_vector_of_mem_dividedPowerSpan C (labels W lam) _ hx
    obtain ⟨Q', hQ', hQ'ν, h⟩ := RootForm.exists_weightComponent_smul_vector_eq C (labels W lam) _
      hQ ν
    exact ⟨Q', hQ', hQ'ν, (RootForm.weightComponent_of_mem C (labels W lam) hxν').symm.trans h⟩
  · rintro ⟨Q, hQ, hQν, rfl⟩
    exact ⟨Submodule.subset_span ⟨Q, hQ, rfl⟩,
      weightSpace_le W lam hlam ν (Submodule.subset_span ⟨Q, hQν, rfl⟩)⟩

end QuantumGroup.IntegrableModule
