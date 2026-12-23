/-
The effective spins of the honeycomb model are its ground states for dominant `J_z`.
-/
import Canon.Lemmas.Honeycomb.SelfEnergy
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliString

/-!
# The embedding of the effective spins

Kitaev's embedding `Υ` maps the space of the effective spins isometrically onto the ground subspace
of the main part `H₀ = -J_z ∑ σᶻσᶻ` of the honeycomb Hamiltonian.

## Main results

* `Honeycomb.hamiltonian_main_apply`: the main part in coordinates.
* `Honeycomb.range_embedding`: the range of the embedding is the ground space of `H₀`.
-/

namespace Honeycomb

open Quantum

variable (L : ℕ) [NeZero L]

/-- The main part `H₀` of the Hamiltonian multiplies the coordinate at a bit string by its
energy. -/
theorem hamiltonian_main_apply (Jz : ℝ)
    (ψ : EuclideanSpace ℂ ((ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2))
    (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    (hamiltonian L 0 0 Jz ψ).ofLp s = (mainEnergy L Jz s : ℂ) * ψ.ofLp s := by
  have hz (j : ZMod L × ZMod (2 * L)) :
      ((pauliZ (j, (0 : Fin 2)) * pauliZ (j, (1 : Fin 2))) ψ).ofLp s =
        (if s (j, 0) = s (j, 1) then 1 else -1) * ψ.ofLp s := by
    have h : ∀ t t' : ZMod 2, t + t' = 0 ↔ t = t' := by decide
    rw [pauliZ_eq_pauliZString, pauliZ_eq_pauliZString, pauliZString_mul, pauliZString_apply,
      add_dotProduct, single_one_dotProduct, single_one_dotProduct]
    exact congrArg (· * _) (if_congr (h _ _) rfl rfl)
  simp only [hamiltonian, mainEnergy, sub_apply, neg_apply, smul_apply, sum_apply,
    PiLp.neg_apply, PiLp.smul_apply, zero_smul, neg_zero, zero_sub, WithLp.ofLp_sum,
    Finset.sum_apply, hz]
  rw [← Finset.sum_mul, Complex.real_smul, ← mul_assoc, ← neg_mul]
  push_cast [apply_ite]
  rfl

/-- No energy in the main part `H₀` of the Hamiltonian is below the ground state energy. -/
theorem groundEnergy_le_mainEnergy (Jz : ℝ) (s : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2) :
    groundEnergy L Jz ≤ mainEnergy L Jz s := by
  have h := mainEnergy_doubled_add L Jz 0 (s + doubled L Jz 0)
  rw [add_comm s, ← add_assoc, ZModModule.add_self, zero_add] at h
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

/-- **The effective spins.**  For `J_z ≠ 0` the range of the embedding `Υ` is the ground space of
the main part `H₀` of the Hamiltonian. -/
theorem range_embedding {Jz : ℝ} (hJz : Jz ≠ 0) :
    LinearMap.range (embedding L Jz).toLinearMap = groundSpace (hamiltonian L 0 0 Jz) := by
  have hd : hamiltonian L 0 0 Jz =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun s => (mainEnergy L Jz s : ℂ)) := by
    ext ψ s
    rw [hamiltonian_main_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  have hsa : IsSelfAdjoint (hamiltonian L 0 0 Jz) := by
    rw [hd, IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    exact congrArg _ (congrArg _ (funext fun s => Complex.conj_ofReal (mainEnergy L Jz s)))
  have hm (m) : mainEnergy L Jz (doubled L Jz m) = groundEnergy L Jz :=
    (mainEnergy_eq_groundEnergy_iff L hJz _).2 (by simp [doubled])
  have hΥ : (hamiltonian L 0 0 Jz).comp (embedding L Jz) =
      (groundEnergy L Jz : ℂ) • embedding L Jz := ext_single fun m => by
    ext s
    rw [ContinuousLinearMap.comp_apply, smul_apply, embedding_single, hamiltonian_main_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases h : s = doubled L Jz m
    · rw [h, hm]
    · rw [if_neg h, mul_zero, mul_zero]
  have hP : (embedding L Jz).comp (ContinuousLinearMap.adjoint (embedding L Jz)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun s =>
        if mainEnergy L Jz s = groundEnergy L Jz then 1 else 0) := ext_single fun s => by
    ext t
    rw [ContinuousLinearMap.comp_apply, embedding_adjoint_single L hJz, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec_diagonal]
    by_cases hst : t = s
    · subst hst
      by_cases h : mainEnergy L Jz t = groundEnergy L Jz <;> simp [h]
    · by_cases h : mainEnergy L Jz s = groundEnergy L Jz <;> simp [h, hst]
  have hleast : IsLeast {μ : ℝ | Module.End.HasEigenvalue
      (hamiltonian L 0 0 Jz).toLinearMap (μ : ℂ)} (groundEnergy L Jz) := by
    refine ⟨Module.End.hasEigenvalue_of_hasEigenvector
      (x := embedding L Jz (EuclideanSpace.single 0 1))
      ⟨Module.End.mem_eigenspace_iff.2 (congrArg (· (EuclideanSpace.single 0 1)) hΥ), ?_⟩,
      fun μ hμ => ?_⟩
    · rw [embedding_single]
      exact fun h => one_ne_zero ((PiLp.single_eq_zero_iff _ _).1 h)
    · obtain ⟨v, hv, h0⟩ := hμ.exists_hasEigenvector
      obtain ⟨s, hs⟩ : ∃ s, v.ofLp s ≠ 0 := by
        by_contra! h
        exact h0 (PiLp.ext h)
      have h := congrArg (fun χ => χ.ofLp s) (Module.End.mem_eigenspace_iff.1 hv)
      have h' := mul_right_cancel₀ hs ((hamiltonian_main_apply L Jz v s).symm.trans h)
      exact (groundEnergy_le_mainEnergy L Jz s).trans_eq (Complex.ofReal_injective h')
  rw [groundSpace_eq_of_isLeast _ hsa _ hleast]
  ext ψ
  rw [Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h => ⟨ContinuousLinearMap.adjoint (embedding L Jz) ψ, ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    exact congrArg (· φ) hΥ
  · refine (congrArg (· ψ) hP).trans ?_
    ext s
    have hs := (hamiltonian_main_apply L Jz ψ s).symm.trans (congrArg (fun χ => χ.ofLp s) h)
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) _ ψ).ofLp s = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    by_cases h0 : ψ.ofLp s = 0
    · rw [h0, mul_zero]
    · rw [if_pos (Complex.ofReal_injective (mul_right_cancel₀ h0 hs)), one_mul]

end Honeycomb
