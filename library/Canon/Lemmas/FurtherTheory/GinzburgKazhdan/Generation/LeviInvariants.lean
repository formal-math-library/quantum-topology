/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.LeviForm
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.PowerSpan

/-!
# Invariant polynomials on a parabolic subalgebra

Let `p` be the parabolic subalgebra of an element `θ` of the Cartan subalgebra.  A polynomial on the
Cartan subalgebra that is invariant under the simple reflections fixing `θ` extends to a polynomial
on `p` that is invariant under `p`.

Such a polynomial is a combination of sums of powers over orbits of weights.  These are combinations
of the traces of powers on the highest eigenspaces of `θ` in irreducible modules.

## Main statements

* `IsLeviInvariant.linearCombination_mem`: sums of powers over invariant families of weights.
* `exists_invariant_form`: the extension of invariant polynomials.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

section Cartan

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {θ : H}

variable (b θ) in
/-- The functions on the Cartan subalgebra that extend to invariant forms of degree `n` on the
parabolic subalgebra, constant along the sum of the root spaces of the positive roots. -/
def extendedForms (n : ℕ) : Submodule K (H → K) where
  carrier := {f | ∃ φ : MultilinearMap K (fun _ : Fin n => L) K,
    (∀ z ∈ parabolic (K := K) (θ : L), ∀ y : Fin n → L, (∀ i, y i ∈ parabolic (K := K) (θ : L)) →
      ∑ i, φ (Function.update y i ⁅z, y i⁆) = 0) ∧
    ∀ h : H, ∀ y ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n},
      (φ fun _ => (h : L) + y) = f h}
  zero_mem' := ⟨0, fun _ _ _ _ => Finset.sum_eq_zero fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f f' ⟨φ, hφ, hf⟩ ⟨φ', hφ', hf'⟩
    refine ⟨φ + φ', fun z hz y hy => ?_, fun h y hy => ?_⟩
    · simp only [add_apply, Finset.sum_add_distrib, hφ z hz y hy, hφ' z hz y hy, add_zero]
    · rw [add_apply, hf h y hy, hf' h y hy, Pi.add_apply]
  smul_mem' := by
    rintro c f ⟨φ, hφ, hf⟩
    refine ⟨c • φ, fun z hz y hy => ?_, fun h y hy => ?_⟩
    · simp only [smul_apply, ← Finset.smul_sum, hφ z hz y hy, smul_zero]
    · rw [smul_apply, hf h y hy, Pi.smul_apply]

open scoped Classical in
variable (b θ) in
/-- The weights of the irreducible module of highest weight `μ` with the same value at `θ` as `μ`,
translated by `-χ`, with their multiplicities. -/
def topWeights (μ χ : Dual K H) : Dual K H →₀ K :=
  (((highestWeightCharacter H b μ).coeff.mapRange ((↑) : ℤ → K) Int.cast_zero).filter
    fun τ => τ θ = μ θ).mapDomain fun τ => τ - χ

open scoped Classical in
theorem topWeights_apply (μ χ τ : Dual K H) : topWeights b θ μ χ τ =
    if (τ + χ) θ = μ θ then ((highestWeightCharacter H b μ).coeff (τ + χ) : K) else 0 := by
  have h := Finsupp.mapDomain_apply (f := fun τ : Dual K H => τ - χ) sub_left_injective
    (((highestWeightCharacter H b μ).coeff.mapRange ((↑) : ℤ → K) Int.cast_zero).filter
      fun τ => τ θ = μ θ) (τ + χ)
  rw [add_sub_cancel_right] at h
  rw [topWeights, h, Finsupp.filter_apply, Finsupp.mapRange_apply]

section TopWeights

variable (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n) {μ χ : Dual K H}
  (hμ : IsDominantWeight H b μ)
  (hχ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → χ (coroot i.1) = 0)

include hθ hμ

/-- The sum of the powers of the weights of highest degree extends to an invariant form. -/
theorem linearCombination_topWeights_mem (hχ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 →
    χ (coroot i.1) = 0) (n : ℕ) :
    Finsupp.linearCombination K (fun ν : Dual K H => (ν : H → K) ^ n) (topWeights b θ μ χ) ∈
      extendedForms b θ n := by
  classical
  have := finiteDimensional_shiftedSimpleModule H hμ
  have := isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  obtain ⟨φ, hφ, h1⟩ := exists_form_of_highest hθ hn hh
    (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m) hχ n
  refine ⟨φ, hφ, fun h y hy => (h1 h y hy).trans ?_⟩
  rw [topWeights, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
  set G := ((highestWeightCharacter H b μ).coeff.mapRange ((↑) : ℤ → K) Int.cast_zero).filter
    fun τ => τ θ = μ θ
  have hG : ∀ τ, G τ = if τ θ = μ θ then (finrank K (formalCharacter.weightSpace H
      (ShiftedSimpleModule H b (μ + halfSumPos H b)) τ) : K) else 0 := fun τ => by
    rw [Finsupp.filter_apply, Finsupp.mapRange_apply, coeff_highestWeightCharacter b hμ,
      Int.cast_natCast]
  have hsub : G.support ⊆ (finite_setOf_weightSpace_ne_bot (H := H)
      (M := ShiftedSimpleModule H b (μ + halfSumPos H b))).toFinset := fun τ hτ =>
    (Set.Finite.mem_toFinset _).2 fun hbot => Finsupp.mem_support_iff.1 hτ (by
      rw [hG, hbot, finrank_bot, Nat.cast_zero, ite_self])
  rw [Finsupp.sum_of_support_subset G hsub _ (by simp), Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hG, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, ite_mul, zero_mul, mul_comm]
  rfl

omit hθ in
include hχ in
/-- The weights of highest degree are an invariant family. -/
theorem isLeviInvariant_topWeights : IsLeviInvariant b θ (topWeights b θ μ χ) where
  exists_int τ hτ i hi hi0 := by
    classical
    have hc : (highestWeightCharacter H b μ).coeff (τ + χ) ≠ 0 := fun h => hτ (by
      rw [topWeights_apply, h, Int.cast_zero, ite_self])
    obtain ⟨z, hz⟩ := exists_int_of_coeff_ne_zero hμ hc i
    exact ⟨z, by rw [← hz, LinearMap.add_apply, hχ i hi hi0, add_zero]⟩
  apply_reflection i hi hi0 τ := by
    classical
    have h1 : (rootSystem H).reflection i χ = χ := by
      rw [RootPairing.reflection_apply, show (rootSystem H).coroot' i χ = 0 from hχ i hi hi0,
        zero_smul, sub_zero]
    have h2 : (rootSystem H).reflection i τ + χ = (rootSystem H).reflection i (τ + χ) := by
      rw [map_add, h1]
    have h3 : (rootSystem H).reflection i (τ + χ) θ = (τ + χ) θ := by
      rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, hi0, smul_zero,
        sub_zero]
    rw [topWeights_apply, topWeights_apply, h2, h3, coeff_highestWeightCharacter_reflection hμ]

/-- The weights of highest degree are the highest one and lower ones. -/
theorem eq_or_exists_pos_of_topWeights_ne_zero {τ : Dual K H} (hτ : topWeights b θ μ χ τ ≠ 0) :
    τ = μ - χ ∨ ∃ k : ℕ, 0 < k ∧
      τ (leviCorootSum b θ) = (μ - χ) (leviCorootSum b θ) - 2 * k := by
  classical
  rw [topWeights_apply] at hτ
  have h1 : (τ + χ) θ = μ θ := by_contra fun h => hτ (if_neg h)
  rw [if_pos h1, coeff_highestWeightCharacter b hμ, Int.cast_natCast] at hτ
  have := isSimpleModule_shiftedSimpleModule H b (μ + halfSumPos H b)
  obtain ⟨g, hg, hn, hh⟩ := exists_highest_shiftedSimpleModule H b μ
  obtain ⟨m, hm, h2⟩ := exists_nat_apply_of_mem_closure hθ
    (sub_mem_closure_of_weightSpace_ne_bot hn hh
      (fun m => IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra K L) hg m)
      fun hbot => hτ (by rw [hbot, finrank_bot, Nat.cast_zero]))
  rw [LinearMap.sub_apply, h1, sub_self] at hm
  obtain ⟨k, hk, hk0⟩ := h2 (Nat.cast_eq_zero.1 hm.symm)
  rcases Nat.eq_zero_or_pos k with h | h
  · exact Or.inl (eq_sub_of_add_eq (sub_eq_zero.1 (hk0 h)).symm)
  · refine Or.inr ⟨k, h, ?_⟩
    rw [← hk, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.add_apply]
    ring

end TopWeights

/-- A family of coefficients that is invariant for the centraliser of `θ` gives a function that
extends to an invariant form. -/
theorem IsLeviInvariant.linearCombination_mem
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n) {F : Dual K H →₀ K}
    (hF : IsLeviInvariant b θ F) (n : ℕ) :
    Finsupp.linearCombination K (fun ν : Dual K H => (ν : H → K) ^ n) F ∈ extendedForms b θ n := by
  classical
  refine hF.mem_of_forall_dominant hθ (S := (extendedForms b θ n).comap
    (Finsupp.linearCombination K fun ν : Dual K H => (ν : H → K) ^ n)) fun ν hν => ?_
  let μ : Dual K H := b.toCoweightBasis.constr K fun i =>
    if (rootSystem H).root i θ = 0 then ν (coroot i.1.1) else 0
  have hμi : ∀ i : b.support, μ (coroot i.1.1) =
      if (rootSystem H).root i θ = 0 then ν (coroot i.1.1) else 0 := fun i => by
    have h := b.toCoweightBasis.constr_basis K (fun i =>
      if (rootSystem H).root i θ = 0 then ν (coroot i.1.1) else 0) i
    rwa [RootPairing.Base.toCoweightBasis_apply] at h
  have hμ : IsDominantWeight H b μ := isDominantWeight_of_forall_mem_support b fun i hi => by
    rw [hμi ⟨i, hi⟩]
    split_ifs with h
    · exact hν i hi h
    · exact ⟨0, Nat.cast_zero.symm⟩
  have hχ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → (μ - ν) (coroot i.1) = 0 :=
    fun i hi hi0 => by rw [LinearMap.sub_apply, hμi ⟨i, hi⟩, if_pos hi0, sub_self]
  refine ⟨_, linearCombination_topWeights_mem hθ hμ hχ n, isLeviInvariant_topWeights hμ hχ, ?_,
    fun τ hτ => ?_⟩
  · rw [topWeights_apply, add_sub_cancel, if_pos rfl, coeff_highestWeightCharacter_self hμ,
      Int.cast_one]
  · simpa only [sub_sub_cancel] using eq_or_exists_pos_of_topWeights_ne_zero hθ hμ hτ

variable (b θ) in
/-- The group generated by the simple reflections that fix `θ`. -/
def leviGroup : Subgroup (H ≃ₗ[K] H) :=
  Subgroup.closure ((rootSystem H).coreflection ''
    {i | i ∈ b.support ∧ (rootSystem H).root i θ = 0})

/-- The elements of this group permute the coroots. -/
theorem exists_apply_coroot_eq {w : H ≃ₗ[K] H} (hw : w ∈ leviGroup b θ) (j : H.root) :
    ∃ k : H.root, w (coroot j.1) = coroot k.1 := by
  induction hw using Subgroup.closure_induction'' generalizing j with
  | one => exact ⟨j, rfl⟩
  | mem w hw =>
    obtain ⟨i, -, rfl⟩ := hw
    exact ⟨(rootSystem H).reflectionPerm i j, ((rootSystem H).coroot_reflectionPerm i j).symm⟩
  | inv_mem w hw =>
    obtain ⟨i, -, rfl⟩ := hw
    rw [RootPairing.coreflection_inv]
    exact ⟨(rootSystem H).reflectionPerm i j, ((rootSystem H).coroot_reflectionPerm i j).symm⟩
  | mul w w' _ _ hw hw' =>
    obtain ⟨k, hk⟩ := hw' j
    obtain ⟨l, hl⟩ := hw k
    exact ⟨l, by rw [← hl, ← hk]; rfl⟩

/-- The group is finite. -/
theorem finite_leviGroup : Finite (leviGroup b θ) := by
  choose k hk using fun (w : leviGroup b θ) => exists_apply_coroot_eq w.2
  refine Finite.of_injective k fun w w' h => Subtype.ext (LinearEquiv.toLinearMap_injective ?_)
  refine LinearMap.ext_on (RootPairing.IsRootSystem.span_coroot_eq_top (P := rootSystem H)) ?_
  rintro _ ⟨j, rfl⟩
  exact (hk w j).trans
    ((congrArg (fun i : H.root => coroot i.1) (congrFun h j)).trans (hk w' j).symm)

/-- The orbit of a linear form with integral values at the coroots is an invariant family. -/
theorem isLeviInvariant_sum_single [Fintype (leviGroup b θ)] {ν : Dual K H}
    (hν : ∀ j : H.root, ∃ z : ℤ, ν (coroot j.1) = z) :
    IsLeviInvariant b θ (∑ w : leviGroup b θ, Finsupp.single (ν ∘ₗ w.1.toLinearMap) (1 : K)) where
  exists_int τ hτ i _ _ := by
    rw [Finsupp.finsetSum_apply] at hτ
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    obtain rfl : ν ∘ₗ w.1.toLinearMap = τ := by_contra fun h => hw (Finsupp.single_eq_of_ne' h)
    obtain ⟨k, hk⟩ := exists_apply_coroot_eq w.2 i
    exact (hν k).imp fun z hz => (congrArg ν hk).trans hz
  apply_reflection i hi hi0 τ := by
    classical
    let s : leviGroup b θ := ⟨_, Subgroup.subset_closure ⟨i, ⟨hi, hi0⟩, rfl⟩⟩
    have hs : ∀ τ : Dual K H, (rootSystem H).reflection i τ = τ ∘ₗ s.1.toLinearMap := fun τ => by
      refine LinearMap.ext fun h => ?_
      rw [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      change _ = τ ((rootSystem H).coreflection i h)
      rw [RootPairing.coreflection_apply, map_sub, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun w => ?_
    have h1 : ν ∘ₗ (w * s).1.toLinearMap = (rootSystem H).reflection i (ν ∘ₗ w.1.toLinearMap) := by
      rw [hs]
      rfl
    rw [Equiv.coe_mulRight, h1, Finsupp.single_apply, Finsupp.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h, RootPairing.reflection_same]
    · rw [← h, RootPairing.reflection_same]

end Cartan

/-- **Invariant polynomials on a parabolic subalgebra.**  A form on the Cartan subalgebra that is
invariant under the simple reflections fixing `θ` extends to a form that is invariant under the
parabolic subalgebra of `θ`. -/
theorem exists_invariant_form {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] (b : (rootSystem H).Base) {θ : H}
    (hθ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 ∨ (rootSystem H).root i θ = 1) {n : ℕ}
    (f : MultilinearMap K (fun _ : Fin n => H) K)
    (hf : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → ∀ h : H,
      (f fun _ => (rootSystem H).coreflection i h) = f fun _ => h) :
    ∃ φ : MultilinearMap K (fun _ : Fin n => L) K,
      (∀ z ∈ parabolic (K := K) (θ : L), ∀ y : Fin n → L, (∀ i, y i ∈ parabolic (K := K) (θ : L)) →
        ∑ i, φ (Function.update y i ⁅z, y i⁆) = 0) ∧
      ∀ h : H, ∀ y ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n},
        (φ fun _ => (h : L) + y) = f fun _ => h := by
  have hθ' : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n := fun i hi =>
    (hθ i hi).elim (fun h => ⟨0, by rw [h, Nat.cast_zero]⟩) fun h => ⟨1, by rw [h, Nat.cast_one]⟩
  suffices (fun h => f fun _ => h) ∈ extendedForms b θ n from this
  have := finite_leviGroup (b := b) (θ := θ)
  have := Fintype.ofFinite (leviGroup b θ)
  let Λ : AddSubgroup (Dual K H) := AddSubgroup.closure (Set.range (rootSystem H).root)
  have hΛ : Submodule.span K (Λ : Set (Dual K H)) = ⊤ := top_le_iff.1 <|
    (RootPairing.IsRootSystem.span_root_eq_top (P := rootSystem H)).ge.trans
      (Submodule.span_mono AddSubgroup.subset_closure)
  have hint : ∀ ν ∈ Λ, ∀ j : H.root, ∃ z : ℤ, ν (coroot j.1) = z := fun ν hν j => by
    induction hν using AddSubgroup.closure_induction with
    | mem ν hν =>
      obtain ⟨i, rfl⟩ := hν
      exact exists_int_root j i
    | zero => exact ⟨0, by simp⟩
    | add ν ν' _ _ h h' =>
      obtain ⟨z, hz⟩ := h
      obtain ⟨z', hz'⟩ := h'
      exact ⟨z + z', by rw [LinearMap.add_apply, hz, hz', Int.cast_add]⟩
    | neg ν _ h =>
      obtain ⟨z, hz⟩ := h
      exact ⟨-z, by rw [LinearMap.neg_apply, hz, Int.cast_neg]⟩
  -- the sum over the group of the translates of a function
  let A : (H → K) →ₗ[K] H → K := ∑ w : leviGroup b θ, LinearMap.funLeft K K w.1
  have hA : powerSpan Λ n ≤ (extendedForms b θ n).comap A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, hν, rfl⟩
    have h := (isLeviInvariant_sum_single (hint ν hν)).linearCombination_mem hθ' n
    simp only [map_sum, Finsupp.linearCombination_single, one_smul] at h
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sum_apply]
    exact h
  have hinv : ∀ w ∈ leviGroup b θ, ∀ h, (f fun _ => w h) = f fun _ => h := fun w hw => by
    induction hw using Subgroup.closure_induction'' with
    | one => exact fun h => rfl
    | mem w hw =>
      obtain ⟨i, ⟨hi, hi0⟩, rfl⟩ := hw
      exact hf i hi hi0
    | inv_mem w hw =>
      obtain ⟨i, ⟨hi, hi0⟩, rfl⟩ := hw
      rw [RootPairing.coreflection_inv]
      exact hf i hi hi0
    | mul w w' _ _ hw hw' => exact fun h => (hw (w' h)).trans (hw' h)
  have h := hA (diagonal_mem_powerSpan hΛ f)
  have h1 : A (fun h => f fun _ => h) =
      (Fintype.card (leviGroup b θ) : K) • fun h => f fun _ => h := by
    funext h
    rw [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [LinearMap.funLeft_apply, hinv _ (Subtype.prop _), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [Submodule.mem_comap, h1] at h
  exact ((extendedForms b θ n).smul_mem_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h

end FurtherTheory.GinzburgKazhdan.Generation
