/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AdaptedDecomposition
import Canon.Lemmas.RootSystem.Normalization

/-!
# Normalising the symmetrizers of the factors

The factors of a decomposition, the level of a twisting and the Verlinde ring with its classes do
not see a positive factor of the symmetrizers, so the data of the factors may be assumed simple.

## Main results

* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.exists_isMultiple`: the normalised factors.
* `KTheory.ConjugationTwisting.hasLevel_iff_of_isMultiple`: the level.
* `Verlinde.exists_ringEquiv_of_isMultiple`: the Verlinde ring.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace Verlinde

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C C' : ∀ j, CartanDatum (I j)} {m : J → ℕ}

/-- **The Verlinde rings of multiples agree**, compatibly with the classes. -/
theorem exists_ringEquiv_of_isMultiple (h : ∀ j, (C j).IsMultiple (C' j) (m j)) (k : J → ℕ) :
    ∃ Ψ : productRing C k ≃+* productRing C' k,
      ∀ (x : ∀ j, {x // x ∈ levelWeights (C j) (k j)})
        (x' : ∀ j, {x // x ∈ levelWeights (C' j) (k j)}),
        (∀ j, (x' j).1 = (x j).1) → Ψ (levelClass C k x) = levelClass C' k x' := by
  have hw : ∀ j σ, σ ∈ levelWeights (C' j) (k j) ↔ σ ∈ levelWeights (C j) (k j) := fun j σ => by
    rw [(h j).levelWeights_eq]
  let e : (∀ j, {σ // σ ∈ levelWeights (C' j) (k j)}) ≃ ∀ j, {σ // σ ∈ levelWeights (C j) (k j)} :=
    Equiv.piCongrRight fun j => Equiv.subtypeEquivRight (hw j)
  let E : ((∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) ≃+*
      ((∀ j, {σ // σ ∈ levelWeights (C' j) (k j)}) → ℂ) :=
    { toFun := fun f σ => f (e σ)
      invFun := fun f σ => f (e.symm σ)
      left_inv := fun f => funext fun σ => congrArg f (e.apply_symm_apply σ)
      right_inv := fun f => funext fun σ => congrArg f (e.symm_apply_apply σ)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have he : ∀ σ j, (e σ j).1 = (σ j).1 := fun σ j =>
    congrArg Subtype.val (Equiv.subtypeEquivRight_apply (hw j) (σ j))
  have hE : ∀ x, E (productClass C k x) = productClass C' k x := fun x => funext fun σ => by
    show productClass C k x (e σ) = _
    simp only [productClass]
    exact Finset.prod_congr rfl fun j _ =>
      ((h j).simpleClass_eq (k j) (x j) (e σ j) (σ j) (he σ j).symm).symm
  have hmap : (productRing C k).map E.toRingHom = productRing C' k := by
    rw [productRing, RingHom.map_closure, productRing]
    congr 1
    rw [← Set.image_comp]
    refine Set.ext fun f => ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, fun j => (h j).levelWeights_eq _ ▸ hx j, (hE x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, fun j => (h j).levelWeights_eq _ ▸ hx j, hE x⟩
  refine ⟨(E.subringMap (s := productRing C k)).trans (RingEquiv.subringCongr hmap),
    fun x x' hx => Subtype.ext ?_⟩
  show E (productClass C k fun j => (x j).1) = productClass C' k fun j => (x' j).1
  rw [hE, funext hx]

end Verlinde

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support}

omit [Fintype J] in
/-- **The factors can be normalised.** -/
theorem IsAdaptedDecomposition.exists_isMultiple (h : IsAdaptedDecomposition G φ H b C e) :
    ∃ (C' : ∀ j, CartanDatum (I j)) (m : J → ℕ), (∀ j, (C j).IsMultiple (C' j) (m j)) ∧
      (∀ j, (C' j).IsSimple) ∧ IsAdaptedDecomposition G φ H b C' e := by
  choose C' m hm hs using fun j =>
    CartanDatum.exists_isMultiple_isSimple (h.isFiniteType j) (h.isIndecomposable j)
  refine ⟨C', m, hm, hs, ⟨fun j => (hs j).1, fun j => (hs j).2.1, fun j i i' => ?_,
    h.pairing_eq_zero⟩, h.coroot_mem⟩
  rw [(hm j).cartan_eq]
  exact h.pairing_eq j i i'

omit [Fintype J] in
/-- Multiples have the same simple factors. -/
theorem isFactorDecomposition_iff_of_isMultiple {C' : ∀ j, CartanDatum (I j)} {m : J → ℕ}
    (hm : ∀ j, (C j).IsMultiple (C' j) (m j)) :
    IsFactorDecomposition H b C' e ↔ IsFactorDecomposition H b C e :=
  ⟨fun h => ⟨fun j => (hm j).isFiniteType_iff.1 (h.isFiniteType j),
      fun j => (hm j).isIndecomposable_iff.1 (h.isIndecomposable j),
      fun j i i' => by rw [h.pairing_eq, (hm j).cartan_eq], h.pairing_eq_zero⟩,
    fun h => ⟨fun j => (hm j).isFiniteType_iff.2 (h.isFiniteType j),
      fun j => (hm j).isIndecomposable_iff.2 (h.isIndecomposable j),
      fun j i i' => by rw [h.pairing_eq, (hm j).cartan_eq], h.pairing_eq_zero⟩⟩

/-- **The level does not see the factor of a symmetrizer.** -/
theorem hasLevel_iff_of_isMultiple {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {ℓ : J → ℤ} {C' : ∀ j, CartanDatum (I j)}
    {m : J → ℕ} (hm : ∀ j, (C j).IsMultiple (C' j) (m j)) :
    HasLevel φ H C' e τ ℓ ↔ HasLevel φ H C e τ ℓ := by
  have h : ∀ (z : ℝ) (y : Σ j, I j), z * (C' y.1).rootNorm (C' y.1).highestRoot /
      (2 * (C' y.1).d y.2) = z * (C y.1).rootNorm (C y.1).highestRoot / (2 * (C y.1).d y.2) :=
    fun z y => by
      have hy : (m y.1 : ℝ) ≠ 0 := by exact_mod_cast (hm y.1).pos.ne'
      rw [(hm y.1).highestRoot_eq, (hm y.1).rootNorm_eq, (hm y.1).d_eq]
      push_cast
      field_simp
  exact ⟨fun ⟨hG, hC, ha⟩ => ⟨hG, (isFactorDecomposition_iff_of_isMultiple hm).1 hC, by
      simpa only [h] using ha⟩,
    fun ⟨hG, hC, ha⟩ => ⟨hG, (isFactorDecomposition_iff_of_isMultiple hm).2 hC, by
      simpa only [h] using ha⟩⟩

end KTheory.ConjugationTwisting
