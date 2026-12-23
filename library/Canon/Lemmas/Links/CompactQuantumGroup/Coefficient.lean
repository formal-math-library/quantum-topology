import Canon.Published.CompactQuantumGroup.Comultiplication

/-!
# Coefficients of unitary corepresentations

Linear maps on the coefficient algebra of a compact quantum group are determined by their values on
coefficients, the coefficients of a corepresentation satisfy the relations of a unitary matrix, and
there are a counit and an antipode.
-/

noncomputable section

open scoped TensorProduct
open CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {hΔ : IsCompactQuantumGroup Δ}

/-- Linear maps on the coefficient algebra that agree on the coefficients are equal. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : coefficientAlgebra hΔ →ₗ[ℂ] M}
    (h : ∀ (m : ℕ) (v : Matrix (Fin m) (Fin m) A) (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m),
      f (coefficient hΔ hv i j) = g (coefficient hΔ hv i j)) : f = g := by
  refine LinearMap.ext fun ⟨a, ha⟩ => ?_
  refine Submodule.span_induction (p := fun a ha => f ⟨a, ha⟩ = g ⟨a, ha⟩) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨m, v, hv, -, i, j, rfl⟩
    exact h m v hv i j
  · exact (map_zero f).trans (map_zero g).symm
  · intro a b ha hb h₁ h₂
    exact (map_add f ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ (· + ·) h₁ h₂).trans (map_add g ⟨a, ha⟩ ⟨b, hb⟩).symm)
  · intro c a ha h₁
    exact (map_smul f c ⟨a, ha⟩).trans ((congrArg (c • ·) h₁).trans (map_smul g c ⟨a, ha⟩).symm)

variable (hΔ) {m : ℕ} {v : Matrix (Fin m) (Fin m) A} (hv : IsUnitaryCorepMatrix Δ v)

/-- The comultiplication of a coefficient. -/
theorem comul_coefficient (i j : Fin m) : comul hΔ (coefficient hΔ hv i j) =
    ∑ k, coefficient hΔ hv i k ⊗ₜ coefficient hΔ hv k j := by
  refine tensorInclusion_injective hΔ ?_
  rw [tensorInclusion_comul, map_sum]
  exact hv.comul_apply i j

/-- The columns of a unitary corepresentation are orthonormal. -/
theorem sum_star_coefficient_mul (i j : Fin m) :
    ∑ k, star (coefficient hΔ hv k i) * coefficient hΔ hv k j = if i = j then 1 else 0 := by
  refine Subtype.ext ?_
  have h := congrFun (congrFun (Unitary.mem_iff.1 hv.mem_unitary).1 i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [apply_ite Subtype.val]
  simpa [coefficient] using h

/-- The rows of a unitary corepresentation are orthonormal. -/
theorem sum_coefficient_mul_star (i j : Fin m) :
    ∑ k, coefficient hΔ hv i k * star (coefficient hΔ hv j k) = if i = j then 1 else 0 := by
  refine Subtype.ext ?_
  have h := congrFun (congrFun (Unitary.mem_iff.1 hv.mem_unitary).2 i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [apply_ite Subtype.val]
  simpa [coefficient] using h

/-- There are an algebra homomorphism `ε` and a linear map `S` with the values of a counit and of an
antipode on the coefficients. -/
theorem exists_counit_antipode : ∃ (ε : coefficientAlgebra hΔ →ₐ[ℂ] ℂ)
    (S : coefficientAlgebra hΔ →ₗ[ℂ] coefficientAlgebra hΔ),
    ∀ (m : ℕ) (v : Matrix (Fin m) (Fin m) A) (hv : IsUnitaryCorepMatrix Δ v) (i j : Fin m),
      ε (coefficient hΔ hv i j) = (if i = j then 1 else 0) ∧
        S (coefficient hΔ hv i j) = star (coefficient hΔ hv j i) := by
  have := hΔ.nontrivial
  obtain ⟨-, δ, ε, S, hδ, -, hε, -, hS, -⟩ := isHopfStarSubalgebra_coefficientAlgebra hΔ
  refine ⟨ε, S, fun m v hv => ?_⟩
  have hc : ∀ i j, δ (coefficient hΔ hv i j) = _ := fun i j => (tensorInclusion_injective hΔ
    ((hδ _).trans (tensorInclusion_comul hΔ _).symm)).trans (comul_coefficient hΔ hv i j)
  have h₁ : ∀ i j, ∑ k, ε (coefficient hΔ hv i k) • coefficient hΔ hv k j =
      coefficient hΔ hv i j := fun i j => by
    simpa [hc] using
      congrArg (TensorProduct.lid ℂ _) (LinearMap.congr_fun hε (coefficient hΔ hv i j))
  have h₂ : ∀ i l, ε (coefficient hΔ hv i l) = if i = l then 1 else 0 := fun i l => by
    refine (algebraMap ℂ (coefficientAlgebra hΔ)).injective ?_
    calc algebraMap ℂ _ (ε (coefficient hΔ hv i l))
        = ∑ k, ε (coefficient hΔ hv i k) •
            ∑ j, coefficient hΔ hv k j * star (coefficient hΔ hv l j) := by
          simp [sum_coefficient_mul_star, Algebra.algebraMap_eq_smul_one]
      _ = ∑ j, (∑ k, ε (coefficient hΔ hv i k) • coefficient hΔ hv k j) *
            star (coefficient hΔ hv l j) := by
          simp only [Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
          exact Finset.sum_comm
      _ = _ := by simp [h₁, sum_coefficient_mul_star]
  have h₃ : ∀ i j, ∑ k, S (coefficient hΔ hv i k) * coefficient hΔ hv k j =
      if i = j then 1 else 0 := fun i j => by
    simpa [hc, h₂] using LinearMap.congr_fun hS (coefficient hΔ hv i j)
  refine fun i l => ⟨h₂ i l, ?_⟩
  calc S (coefficient hΔ hv i l)
      = ∑ k, S (coefficient hΔ hv i k) *
          ∑ j, coefficient hΔ hv k j * star (coefficient hΔ hv l j) := by
        simp [sum_coefficient_mul_star]
    _ = ∑ j, (∑ k, S (coefficient hΔ hv i k) * coefficient hΔ hv k j) *
          star (coefficient hΔ hv l j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by simp [h₃]

end Published.CompactQuantumGroup

end
