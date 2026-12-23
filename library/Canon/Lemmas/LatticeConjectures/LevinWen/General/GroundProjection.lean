import Canon.Quantum.GroundSpace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The ground projection of a Hamiltonian of commuting idempotents

For a self-adjoint `-∑ i, P i` with commuting idempotents `P i`, the product of all of them, when
it is not zero, is the orthogonal projection onto the ground space. The single `P i` need not be
self-adjoint.

## Main results

* `LatticeConjectures.eigenvalue_sum_idempotent`: the eigenvalues of a sum of commuting
  idempotents.
* `LatticeConjectures.starProjection_groundSpace_eq`: the product is the ground projection.
-/

namespace LatticeConjectures

open Quantum (groundSpace groundEnergy)

variable {ι κ : Type*} [Fintype ι]

/-- An eigenvalue of a sum of commuting idempotents is a number of them, and when it is their
total number the eigenvector is fixed by all. -/
theorem eigenvalue_sum_idempotent {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P : κ → E →ₗ[ℂ] E) (hidem : ∀ i, P i * P i = P i) (hcomm : ∀ i j, Commute (P i) (P j))
    (s : Finset κ) {ψ : E} {μ : ℂ} (h0 : ψ ≠ 0) (hψ : (∑ i ∈ s, P i) ψ = μ • ψ) :
    ∃ k : ℕ, k ≤ s.card ∧ μ = k ∧ (k = s.card → ∀ i ∈ s, P i ψ = ψ) := by
  classical
  induction s using Finset.induction generalizing ψ μ with
  | empty =>
    refine ⟨0, le_rfl, ?_, fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
    simp only [Finset.sum_empty, LinearMap.zero_apply] at hψ
    simpa [h0] using hψ.symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, LinearMap.add_apply] at hψ
    have hc : Commute (P a) (∑ i ∈ s, P i) := Commute.sum_right _ _ _ fun i _ => hcomm a i
    have hpp : P a (P a ψ) = P a ψ := LinearMap.congr_fun (hidem a) ψ
    have hx : (∑ i ∈ s, P i) (P a ψ) = (μ - 1) • P a ψ := by
      rw [show (∑ i ∈ s, P i) (P a ψ) = P a ((∑ i ∈ s, P i) ψ) from
        (LinearMap.congr_fun hc.eq ψ).symm, eq_sub_of_add_eq' hψ]
      rw [map_sub, map_smul, hpp, sub_smul, one_smul]
    by_cases hy : ψ - P a ψ = 0
    · have hfix : P a ψ = ψ := (sub_eq_zero.1 hy).symm
      rw [hfix] at hx
      obtain ⟨k, hk, hμ, hall⟩ := ih h0 hx
      refine ⟨k + 1, by rw [Finset.card_insert_of_notMem ha]; omega, ?_, fun hk' i hi => ?_⟩
      · push_cast
        rw [← hμ, sub_add_cancel]
      · rw [Finset.card_insert_of_notMem ha] at hk'
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hfix
        · exact hall (by omega) i hi
    · have hy' : (∑ i ∈ s, P i) (ψ - P a ψ) = μ • (ψ - P a ψ) := by
        rw [map_sub, hx, eq_sub_of_add_eq' hψ]
        module
      obtain ⟨k, hk, hμ, -⟩ := ih hy hy'
      refine ⟨k, by rw [Finset.card_insert_of_notMem ha]; omega, hμ, fun hk' => ?_⟩
      rw [Finset.card_insert_of_notMem ha] at hk'
      omega

variable [Fintype κ] (P : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  {H Q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- For a self-adjoint `H = -∑ i, P i` with commuting idempotents `P i`, a non-zero idempotent
`Q` that all of them absorb and that fixes their common fixed vectors is the orthogonal
projection onto the ground space of `H`. -/
theorem starProjection_groundSpace_eq (hidem : ∀ i, P i * P i = P i)
    (hcomm : ∀ i j, Commute (P i) (P j)) (hH : H = -∑ i, P i) (hsa : IsSelfAdjoint H)
    (hleft : ∀ i, P i * Q = Q) (hright : ∀ i, Q * P i = Q)
    (hfix : ∀ ψ, (∀ i, P i ψ = ψ) → Q ψ = ψ) (hne : Q ≠ 0) :
    (groundSpace H).starProjection = Q := by
  classical
  set n : ℕ := Fintype.card κ
  have happly : ∀ ψ, (∀ i, P i ψ = ψ) → H ψ = (-(n : ℂ)) • ψ := fun ψ h => by
    rw [hH]
    simp [h, n, Nat.cast_smul_eq_nsmul]
  have hrange : ∀ v i, P i (Q v) = Q v := fun v i =>
    congrArg (fun A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => A v) (hleft i)
  have heig : ∀ {ψ : EuclideanSpace ℂ ι} {μ : ℂ}, ψ ≠ 0 → H ψ = μ • ψ →
      ∃ k : ℕ, k ≤ n ∧ μ = -(k : ℂ) ∧ (k = n → ∀ i, P i ψ = ψ) := by
    intro ψ μ h0 hψ
    obtain ⟨k, hk, hμ, hall⟩ := eigenvalue_sum_idempotent
      (fun i => (P i : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι))
      (fun i => LinearMap.ext fun v =>
        congrArg (fun A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => A v) (hidem i))
      (fun i j => LinearMap.ext fun v =>
        congrArg (fun A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => A v) (hcomm i j).eq)
      Finset.univ h0 (μ := -μ) (by
        rw [LinearMap.sum_apply, neg_smul, ← hψ, hH]
        simp)
    exact ⟨k, hk, by rw [← hμ, neg_neg], fun h i => hall h i (Finset.mem_univ i)⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v, Q v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  have henergy : groundEnergy H = -(n : ℝ) := by
    have hmem : -(n : ℝ) ∈
        {μ : ℝ | Module.End.HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
          (μ : ℂ)} :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa using happly _ (hrange v₀)), hv₀⟩
    have hlow : -(n : ℝ) ∈ lowerBounds
        {μ : ℝ | Module.End.HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
          (μ : ℂ)} := fun μ hμ => by
      obtain ⟨ψ, hψ, h0⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
      obtain ⟨k, hk, hμk, -⟩ := heig h0 (Module.End.mem_eigenspace_iff.1 hψ)
      have : μ = -(k : ℝ) := by exact_mod_cast hμk
      rw [this, neg_le_neg_iff]
      exact_mod_cast hk
    exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)
  have hground : ∀ ψ, ψ ∈ groundSpace H ↔ ∀ i, P i ψ = ψ := by
    intro ψ
    rw [groundSpace, if_pos hsa, henergy, Module.End.mem_eigenspace_iff]
    constructor
    · intro h
      rcases eq_or_ne ψ 0 with rfl | h0
      · simp
      obtain ⟨k, -, hk, hall⟩ := heig (μ := -(n : ℂ)) h0 (by simpa using h)
      refine hall ?_
      exact_mod_cast (neg_injective hk).symm
    · intro h
      simpa using happly ψ h
  have hsym : (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric := hsa.isSymmetric
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  refine ContinuousLinearMap.ext fun v => ?_
  suffices hb : ∀ j, (groundSpace H).starProjection (b j) = Q (b j) by
    rw [← b.sum_repr v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hb]
  intro j
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, H (b j) = (μ : ℂ) • b j :=
    ⟨_, hsym.apply_eigenvectorBasis _ j⟩
  by_cases hfix' : ∀ i, P i (b j) = b j
  · rw [hfix _ hfix', Submodule.starProjection_eq_self_iff.2 ((hground _).2 hfix')]
  · have hne' : (μ : ℂ) ≠ -(n : ℂ) := fun h => hfix' ((hground _).1 (by
      rw [groundSpace, if_pos hsa, henergy, Module.End.mem_eigenspace_iff]
      simpa [← h] using hμ))
    have hQH : H (Q (b j)) = Q (H (b j)) := by
      rw [happly _ (hrange _), hH]
      have hr : ∀ i, Q (P i (b j)) = Q (b j) := fun i =>
        congrArg (fun A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => A (b j)) (hright i)
      simp [hr, n, Nat.cast_smul_eq_nsmul]
    rw [hμ, map_smul, happly _ (hrange _)] at hQH
    have hzero : Q (b j) = 0 := by
      by_contra h
      exact hne' (smul_left_injective ℂ h hQH.symm)
    rw [hzero, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro g hg
    have h1 := hsym g (b j)
    have h2 := happly g ((hground g).1 hg)
    simp only [ContinuousLinearMap.coe_coe, h2, hμ, inner_smul_left, inner_smul_right,
      map_neg, map_natCast] at h1
    by_contra h
    exact hne' (mul_right_cancel₀ h h1).symm

end LatticeConjectures
