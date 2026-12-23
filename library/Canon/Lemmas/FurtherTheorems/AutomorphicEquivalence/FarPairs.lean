/-
Qubits with an interaction between pairs at any distance.
-/
import Canon.Lemmas.LatticeDynamics.EvolutionComparison
import Canon.Lemmas.LatticeDynamics.LiebRobinson
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.TwoSiteResponse

/-!
# Pairs of qubits at any distance

The qubit `0` of a half-line interacts with every other qubit in the same way, however distant. In
the time `π` an observable of the qubit `0` reaches all of them.

* `FurtherTheorems.AutomorphicEquivalence.farPairs`: the interaction.
* `FurtherTheorems.AutomorphicEquivalence.two_le_norm_commutator_pair`: the spreading in one pair.
-/

open LatticeDynamics hiding volumeHamiltonian
open Quantum.Lattice Quantum.Lattice.TwoSiteResponse

namespace FurtherTheorems.AutomorphicEquivalence

section Volume

variable {Γ : Type*} [DecidableEq Γ] {d : Γ → ℕ}

/-- Operators of disjoint sets of sites commute in every volume. -/
theorem includeOp_mul_comm {Λ X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (h : Disjoint X Y)
    (A : VolumeOp d X) (B : VolumeOp d Y) :
    includeOp hX A * includeOp hY B = includeOp hY B * includeOp hX A :=
  (isLocalNet_volumeNet Λ).commute h _ (includeOp_mem_volumeNet hX A) _
    (includeOp_mem_volumeNet hY B)

/-- The inclusions do not increase the norm. -/
theorem norm_includeOp_le {Λ X : Finset Γ} (hX : X ⊆ Λ) (A : VolumeOp d X) :
    ‖includeOp hX A‖ ≤ ‖A‖ := by
  rw [← includeHom_apply]
  exact NonUnitalStarAlgHom.norm_apply_le (includeHom hX) A

/-- Without terms the Hamiltonian is zero. -/
theorem volumeHamiltonian_zero (Λ : Finset Γ) :
    volumeHamiltonian (fun X => (0 : VolumeOp d X)) Λ = 0 :=
  Finset.sum_eq_zero fun X _ => by rw [← includeHom_apply, map_zero]

/-- Including a volume in itself changes nothing. -/
theorem includeOp_of_subset_rfl {X : Finset Γ} (h : X ⊆ X) (A : VolumeOp d X) :
    includeOp h A = A :=
  opMatrix_injective (Matrix.ext fun u v => by
    rw [opMatrix_includeOp, if_pos fun i hi => absurd i.2 hi])

/-- Without a Hamiltonian nothing evolves. -/
theorem heisenberg_of_eq_zero {A : Type*} [CStarAlgebra A] {H : A} (h : H = 0) (t : ℝ) (a : A) :
    heisenberg H t a = a := by
  simp [h, heisenberg]

/-- The commutator of an evolved observable with another is at most twice the product of the norms,
and it is zero when one of the observables is on the empty set. -/
theorem norm_commutator_heisenberg_le {Ψ : ∀ X : Finset Γ, VolumeOp d X}
    (hΨ : ∀ X, IsSelfAdjoint (Ψ X)) {Λ X Y : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : VolumeOp d X) (B : VolumeOp d Y) (t : ℝ) :
    ‖heisenberg (volumeHamiltonian Ψ Λ) t (includeOp hX A) * includeOp hY B -
        includeOp hY B * heisenberg (volumeHamiltonian Ψ Λ) t (includeOp hX A)‖ ≤
      if X.Nonempty ∧ Y.Nonempty then 2 * ‖A‖ * ‖B‖ else 0 := by
  have hP := isLocalNet_volumeNet (d := d) Λ
  have hall : ∀ a : VolumeOp d Λ, a ∈ volumeNet d Λ Λ := fun a => by
    simpa [includeOp_of_subset_rfl] using includeOp_mem_volumeNet (subset_refl Λ) a
  set T := heisenberg (volumeHamiltonian Ψ Λ) t (includeOp hX A)
  split_ifs with h
  · calc ‖T * includeOp hY B - includeOp hY B * T‖ ≤ 2 * ‖T‖ * ‖includeOp hY B‖ :=
          norm_commutator_le _ _
      _ ≤ 2 * ‖A‖ * ‖B‖ := by
          gcongr
          exacts [(norm_heisenberg_le (isSelfAdjoint_volumeHamiltonian Λ hΨ) t _).trans
            (norm_includeOp_le hX A), norm_includeOp_le hY B]
  · refine norm_le_zero_iff.2 (sub_eq_zero.2 ?_)
    rcases Finset.eq_empty_or_nonempty Y with rfl | hY'
    · exact hP.commute (Finset.disjoint_empty_right Λ) _ (hall T) _ (includeOp_mem_volumeNet hY B)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 fun hX' => h ⟨hX', hY'⟩
      have hc : Commute (volumeHamiltonian Ψ Λ) (includeOp hX A) :=
        hP.commute (Finset.disjoint_empty_right Λ) _ (hall _) _ (includeOp_mem_volumeNet hX A)
      have hT : T = includeOp hX A := by
        have := heisenberg_add_of_commute (Commute.zero_left (volumeHamiltonian Ψ Λ)) hc t
        rwa [zero_add, heisenberg_of_eq_zero rfl] at this
      rw [hT]
      exact hP.commute (Finset.disjoint_empty_left Y) _ (includeOp_mem_volumeNet hX A) _
        (includeOp_mem_volumeNet hY B)

end Volume

/-- The sign of a qubit. -/
def signMatrix : M₂ := !![1, 0; 0, -1]

/-- The flip of a qubit. -/
def flipMatrix : M₂ := !![0, 1; 1, 0]

section Pair

variable {A : Type*} [CStarAlgebra A] {f g : M₂ →⋆ₐ[ℂ] A}

/-- After the time `π` the sign of one qubit of a pair has spread to the other. -/
theorem heisenberg_pair (hc : ∀ a b, Commute (f a) (g b)) :
    heisenberg (f plusMatrix * g plusMatrix) Real.pi (f signMatrix) =
      -(f signMatrix * g flipMatrix) := by
  have hP := isStarProjection_plus hc
  have h1 : plusMatrix * signMatrix * plusMatrix = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [plusMatrix, signMatrix]
  have h2 : plusMatrix * signMatrix + signMatrix * plusMatrix = signMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [plusMatrix, signMatrix]
  have h3 : (1 : M₂) - (2 : ℂ) • plusMatrix = -flipMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [plusMatrix, flipMatrix]
  have h4 : f plusMatrix * g plusMatrix * f signMatrix +
      f signMatrix * (f plusMatrix * g plusMatrix) = f signMatrix * g plusMatrix := by
    rw [← mul_one (f signMatrix), ← map_one g, prod_mul_prod hc, prod_mul_prod hc, mul_one, one_mul,
      ← add_mul, ← map_add, h2, map_one, mul_one]
  have h5 : f plusMatrix * g plusMatrix * f signMatrix * (f plusMatrix * g plusMatrix) = 0 := by
    rw [← mul_one (f signMatrix), ← map_one g, prod_mul_prod hc, prod_mul_prod hc, h1, map_zero,
      zero_mul]
  have h6 : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  rw [heisenberg, ← neg_smul, exp_smul_projection hP, exp_smul_projection hP, Complex.exp_neg, h6]
  calc _ = f signMatrix - (2 : ℂ) • (f plusMatrix * g plusMatrix * f signMatrix +
        f signMatrix * (f plusMatrix * g plusMatrix)) +
        (4 : ℂ) • (f plusMatrix * g plusMatrix * f signMatrix * (f plusMatrix * g plusMatrix)) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
    _ = f signMatrix * g ((1 : M₂) - (2 : ℂ) • plusMatrix) := by
        rw [h4, h5, map_sub, map_one, map_smul, mul_sub, mul_one, mul_smul_comm, smul_zero,
          add_zero]
    _ = _ := by rw [h3, map_neg, mul_neg]

/-- The commutator of the spread sign with the sign of the other qubit is large. -/
theorem two_le_norm_commutator_pair [Nontrivial A] (hc : ∀ a b, Commute (f a) (g b)) :
    2 ≤ ‖heisenberg (f plusMatrix * g plusMatrix) Real.pi (f signMatrix) * g signMatrix -
      g signMatrix * heisenberg (f plusMatrix * g plusMatrix) Real.pi (f signMatrix)‖ := by
  set J : M₂ := flipMatrix * signMatrix - signMatrix * flipMatrix with hJ
  have h1 : signMatrix * signMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [signMatrix]
  have h2 : J * J = (-4 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [hJ, signMatrix, flipMatrix]
  have h3 : heisenberg (f plusMatrix * g plusMatrix) Real.pi (f signMatrix) * g signMatrix -
      g signMatrix * heisenberg (f plusMatrix * g plusMatrix) Real.pi (f signMatrix) =
      -(f signMatrix * g J) := by
    rw [heisenberg_pair hc, hJ, map_sub, map_mul, map_mul, mul_sub, ← mul_assoc (f signMatrix),
      ← mul_assoc (f signMatrix), (hc signMatrix signMatrix).eq]
    noncomm_ring
  rw [h3, norm_neg]
  have h4 : f signMatrix * g J * (f signMatrix * g J) = (-4 : ℂ) • 1 := by
    rw [prod_mul_prod hc, h1, h2, map_one, one_mul, map_smul, map_one]
  have h5 := norm_mul_le (f signMatrix * g J) (f signMatrix * g J)
  rw [h4, norm_smul, CStarRing.norm_one] at h5
  norm_num at h5
  nlinarith [norm_nonneg (f signMatrix * g J)]

end Pair

/-- The interaction with a projection on the qubits `0` and `n`, for every `n`. -/
noncomputable def farPairs (X : Finset ℕ) : VolumeOp (Qubits ℕ) X :=
  if X.card = 2 then pairTerm 0 (X.sup id) X else 0

/-- The operators of a qubit in a volume. -/
noncomputable def atQubit {Λ : Finset ℕ} {j : ℕ} (h : j ∈ Λ) : M₂ →⋆ₐ[ℂ] VolumeOp (Qubits ℕ) Λ :=
  (includeHom (Finset.singleton_subset_iff.2 h)).comp (siteHom j)

/-- The Hamiltonian of the interaction in the volume of the qubits `0` and `n`. -/
theorem volumeHamiltonian_farPairs {n : ℕ} (hn : n ≠ 0) :
    volumeHamiltonian farPairs {0, n} =
      atQubit (Finset.mem_insert_self 0 {n}) plusMatrix *
        atQubit (Finset.mem_insert_of_mem (Finset.mem_singleton_self n)) plusMatrix := by
  have hcard : ({0, n} : Finset ℕ).card = 2 := Finset.card_pair hn.symm
  have hsup : ({0, n} : Finset ℕ).sup id = n := by simp
  rw [volumeHamiltonian, Finset.sum_eq_single ⟨{0, n}, Finset.mem_powerset_self _⟩]
  · rw [includeOp_of_subset_rfl, farPairs, if_pos hcard, hsup, pairTerm, dif_pos rfl]
    simp [atQubit]
  · rintro ⟨X, hX⟩ - hne
    have : X.card ≠ 2 := fun h => hne (Subtype.ext (Finset.eq_of_subset_of_card_le
      (Finset.mem_powerset.1 hX) (by rw [hcard, h])))
    rw [← includeHom_apply, farPairs, if_neg this, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The terms of the interaction are self-adjoint. -/
theorem isSelfAdjoint_farPairs (X : Finset ℕ) : IsSelfAdjoint (farPairs X) := by
  have hz : ∀ Z : Finset ℕ, IsSelfAdjoint (0 : VolumeOp (Qubits ℕ) Z) := fun Z =>
    isSelfAdjoint_iff.2 (star_zero (VolumeOp (Qubits ℕ) Z))
  rw [farPairs]
  split_ifs with h
  · rw [pairTerm]
    split_ifs with h'
    · have hne : (0 : ℕ) ≠ X.sup id := fun h0 => by
        rw [← h', ← h0] at h
        simp at h
      generalize X.sup id = n at h' hne
      subst h'
      rw [← includeHom_apply, ← includeHom_apply, isSelfAdjoint_iff, star_mul, ← map_star,
        ← map_star, ← map_star, ← map_star, isSelfAdjoint_plus.star_eq, includeHom_apply,
        includeHom_apply]
      exact includeOp_mul_comm _ _ (Finset.disjoint_singleton.2 hne.symm) _ _
    · exact hz X
  · exact hz X

/-- The sign of a qubit is unitary. -/
theorem siteHom_signMatrix_mem_unitary (j : ℕ) :
    siteHom j signMatrix ∈ unitary (VolumeOp (Qubits ℕ) {j}) := by
  have h1 : star signMatrix = signMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [signMatrix]
  have h2 : signMatrix * signMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [signMatrix]
  rw [Unitary.mem_iff, ← map_star, h1, ← map_mul, h2, map_one]
  exact ⟨rfl, rfl⟩

/-- The interaction whose only term is a projection of the qubit `0`. -/
noncomputable def oneQubit (X : Finset ℕ) : VolumeOp (Qubits ℕ) X :=
  if h : {0} = X then h ▸ siteHom 0 plusMatrix else 0

/-- The Hamiltonian of that interaction. -/
theorem volumeHamiltonian_oneQubit {Λ : Finset ℕ} (h : 0 ∈ Λ) :
    volumeHamiltonian oneQubit Λ = atQubit h plusMatrix := by
  rw [volumeHamiltonian, Finset.sum_eq_single ⟨{0}, Finset.mem_powerset.2
    (Finset.singleton_subset_iff.2 h)⟩]
  · rw [oneQubit, dif_pos rfl, ← includeHom_apply]
    rfl
  · rintro ⟨X, hX⟩ - hne
    rw [← includeHom_apply, oneQubit, dif_neg fun h => hne (Subtype.ext h.symm), map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The term is self-adjoint. -/
theorem isSelfAdjoint_oneQubit (X : Finset ℕ) : IsSelfAdjoint (oneQubit X) := by
  rw [oneQubit]
  split_ifs with h
  · subst h
    rw [isSelfAdjoint_iff, ← map_star, isSelfAdjoint_plus.star_eq]
  · exact isSelfAdjoint_iff.2 (star_zero (VolumeOp (Qubits ℕ) X))

/-- The dynamics of a qubit by a multiple of the projection. -/
theorem heisenberg_smul_plus {A : Type*} [CStarAlgebra A] (f : M₂ →⋆ₐ[ℂ] A) (c t : ℝ) (m : M₂) :
    heisenberg ((c : ℂ) • f plusMatrix) t (f m) =
      f ((1 + (Complex.exp (t * c * Complex.I) - 1) • plusMatrix) * m *
        (1 + (Complex.exp (-(t * c * Complex.I)) - 1) • plusMatrix)) := by
  have hP : IsStarProjection (f plusMatrix) := by
    refine ⟨show _ * _ = _ by rw [← map_mul, plus_mul_plus], ?_⟩
    rw [isSelfAdjoint_iff, ← map_star, isSelfAdjoint_plus.star_eq]
  rw [heisenberg, smul_smul, ← neg_smul, exp_smul_projection hP, exp_smul_projection hP, map_mul,
    map_mul, map_add, map_add, map_one, map_smul, map_smul,
    show Complex.I * t * c = t * c * Complex.I by ring]

end FurtherTheorems.AutomorphicEquivalence
