/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveCells

/-!
# The monodromies of a twisting of a level

The level of a twisting is read on the torus of the simple coroots.  That torus is a homomorphism
which is trivial at the integers, and the monodromies along its simple loops are the rows of the
Cartan matrices of the simple factors, up to the levels and the lengths of the roots.

## Main results

* `KTheory.ConjugationTwisting.HasLevel.isAdaptedDecomposition`: the torus lies in the group.
* `KTheory.ConjugationTwisting.HasLevel.exists_monodromy`: the monodromies of a level.
* `KTheory.ConjugationTwisting.hasLevel_of_monodromies`: the level from the monodromies.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {k : J → ℤ}

omit [Fintype J] in
/-- The integral pairings of the simple roots of one factor. -/
theorem IsFactorDecomposition.pairingIn_eq (hC : IsFactorDecomposition H b C e) (j : J)
    (i i' : I j) : (rootSystem H).pairingIn ℤ (e ⟨j, i'⟩ : H.root) (e ⟨j, i⟩ : H.root) =
      (C j).cartan i i' := by
  have h := (rootSystem H).algebraMap_pairingIn ℤ (e ⟨j, i'⟩ : H.root) (e ⟨j, i⟩ : H.root)
  rw [hC.pairing_eq, eq_intCast] at h
  exact_mod_cast h

omit [Fintype J] in
/-- The integral pairings of the simple roots of different factors. -/
theorem IsFactorDecomposition.pairingIn_eq_zero (hC : IsFactorDecomposition H b C e) {j j' : J}
    (hj : j ≠ j') (i : I j) (i' : I j') :
    (rootSystem H).pairingIn ℤ (e ⟨j', i'⟩ : H.root) (e ⟨j, i⟩ : H.root) = 0 := by
  have h := (rootSystem H).algebraMap_pairingIn ℤ (e ⟨j', i'⟩ : H.root) (e ⟨j, i⟩ : H.root)
  rw [hC.pairing_eq_zero j j' i i' hj, eq_intCast] at h
  exact_mod_cast h

/-- **The torus of the coroots lies in a group with a twisting of a level.** -/
theorem HasLevel.isAdaptedDecomposition (h : HasLevel φ H C e τ k) :
    IsAdaptedDecomposition G φ H b C e := by
  classical
  obtain ⟨a, ha, -⟩ := h.exists_torus
  refine ⟨h.isFactorDecomposition, fun x t => ?_⟩
  have hx := ha (Pi.single x t)
  rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul]) (by simp),
    Pi.single_eq_same] at hx
  rw [← hx]
  exact Submonoid.mem_map.2 ⟨_, (a (Pi.single x t)).2, rfl⟩

open Classical in
/-- **The level in terms of the Cartan matrices of the simple factors.** -/
theorem HasLevel.exists_monodromy (h : HasLevel φ H C e τ k) :
    ∃ a : ((Σ j, I j) → ℝ) → G,
      (∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
        ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))) ∧
      (∀ y y', a (y + y') = a y * a y') ∧ (∀ m : (Σ j, I j) → ℤ, a (fun x => (m x : ℝ)) = 1) ∧
      ∀ (j : J) (i : I j), ∃ ℓ : (Σ j, I j) → ℝ,
        (∀ i', ℓ ⟨j, i'⟩ =
          k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot / (2 * (C j).d i')) ∧
        (∀ j', j' ≠ j → ∀ i', ℓ ⟨j', i'⟩ = 0) ∧
        τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨j, i⟩ s))) ℓ := by
  obtain ⟨B, σ, hB, hpt⟩ := h.isAdaptedDecomposition.exists_isFactorFrame h.isCompactForm
  have hC := h.isFactorDecomposition
  obtain ⟨a, ha, hm⟩ := h.exists_torus
  have ha' (y) : toMatrix G (a y) = LieStrata.torusPoint B φ y := (ha y).trans (hpt y).symm
  refine ⟨a, ha, fun y y' => Subtype.ext (Subtype.ext ?_), fun m => Subtype.ext (Subtype.ext ?_),
    fun j i => ⟨_, fun i' => ?_, fun j' hj i' => ?_, hm ⟨j, i⟩⟩⟩
  · change toMatrix G (a (y + y')) = toMatrix G (a y) * toMatrix G (a y')
    rw [ha', ha', ha', hB.toIsCompactFrame.torusPoint_add]
  · change toMatrix G (a fun x => (m x : ℝ)) = 1
    rw [ha', (hB.toIsCompactFrame.torusPoint_eq_one_iff _).2 fun x => ⟨m x, rfl⟩]
  · rw [hC.pairingIn_eq]
  · rw [hC.pairingIn_eq_zero hj.symm, Int.cast_zero, mul_zero, zero_mul, zero_div]

open Classical in
/-- **A twisting has a level** when its monodromies are those of the Cartan matrices. -/
theorem hasLevel_of_monodromies (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hC : IsFactorDecomposition H b C e) {a : ((Σ j, I j) → ℝ) → G}
    (ha : ∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (hm : ∀ (j : J) (i : I j), ∃ ℓ : (Σ j, I j) → ℝ,
      (∀ i', ℓ ⟨j, i'⟩ =
        k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot / (2 * (C j).d i')) ∧
      (∀ j', j' ≠ j → ∀ i', ℓ ⟨j', i'⟩ = 0) ∧
      τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨j, i⟩ s))) ℓ) :
    HasLevel φ H C e τ k := by
  refine ⟨hG, hC, a, ha, fun ⟨j, i⟩ => ?_⟩
  obtain ⟨ℓ, hℓ, hℓ₀, hmono⟩ := hm j i
  convert hmono using 1
  refine funext fun ⟨j', i'⟩ => ?_
  obtain rfl | hj := eq_or_ne j' j
  · rw [hC.pairingIn_eq, hℓ]
  · rw [hC.pairingIn_eq_zero hj.symm, hℓ₀ j' hj, Int.cast_zero, mul_zero, zero_mul, zero_div]

end KTheory.ConjugationTwisting
