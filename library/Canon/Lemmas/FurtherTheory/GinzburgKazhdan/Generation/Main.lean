/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Equivariant
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Extension
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.GradedBasis
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.LeadingTerm
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.LeviInvariants
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.RaisingOperator

/-!
# Equivariant polynomial maps with given values at the highest weight vector

Let `M` be an irreducible module of a semisimple Lie algebra, with highest weight vector `v` of
weight `κ`.  Equivariant polynomial maps from the Lie algebra to the linear maps from `M` to a
finite-dimensional module are determined by their values at `v`, and this file shows that there are
enough of them.

## Main results

* `exists_equivariant_linearIndependent`: independent vectors of weight `κ` give such maps whose
  values at a sum of simple root vectors and `v` are independent.
* `exists_equivariant_of_invariant`: a polynomial on the Cartan subalgebra that is invariant under
  the stabiliser of `κ` in the Weyl group gives such a map to the endomorphisms of `M`, with the
  values of the polynomial as eigenvalues at `v`.
-/

noncomputable section

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {κ : Dual K H}

/-- The simple roots take any values at an element of the Cartan subalgebra. -/
theorem exists_forall_root_apply_eq (b : (rootSystem H).Base) (c : H.root → K) :
    ∃ θ : H, ∀ i ∈ b.support, (rootSystem H).root i θ = c i := by
  refine ⟨(evalEquiv K H).symm (b.toWeightBasis.constr K fun i => c i), fun i hi => ?_⟩
  rw [apply_evalEquiv_symm_apply]
  simpa using b.toWeightBasis.constr_basis K (fun i => c i) ⟨i, hi⟩

/-- The positive part of the Lie algebra, with the Cartan subalgebra, lies in every parabolic
subalgebra that it defines. -/
theorem parabolic_principalElement_le {θ : H}
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n) :
    parabolic (K := K) (principalElement b : L) ≤ parabolic (θ : L) := by
  obtain ⟨J, _, _, x, ξ, -, hxJ, hx⟩ := exists_basis_gradedPart (principalElement b) {n | 0 ≤ n}
  have hmem (j : J) : x j ∈ parabolic (K := K) (θ : L) := by
    obtain ⟨-, h, hj⟩ | ⟨α, ⟨n, hn, hα⟩, hxα⟩ := hx j
    · rw [hj]
      exact coe_mem_parabolic h
    · rw [root_principalElement, Int.cast_inj] at hα
      obtain ⟨m, hm⟩ := exists_nat_root_apply hθ (α := α) (b.isPos_iff'.2 (hα ▸ hn))
      exact mem_gradedPart_of_mem_rootSpace (S := {n | 0 ≤ n}) (hm.trans (Int.cast_natCast m).symm)
        (Int.natCast_nonneg m) hxα
  intro z hz
  have hz' : z ∈ Submodule.span K (Set.range x) := hxJ.ge hz
  exact Submodule.span_induction (p := fun z _ => z ∈ parabolic (K := K) (θ : L))
    (by rintro _ ⟨j, rfl⟩; exact hmem j) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun c _ _ => Submodule.smul_mem (parabolic (K := K) (θ : L)).toSubmodule c) hz'

section Irreducible

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M] {v : M}

/-- The highest weight of a finite-dimensional module is dominant. -/
theorem isDominantWeight_of_primitive (hv0 : v ≠ 0)
    (hv : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hκ : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) : IsDominantWeight H b κ := fun α hα => by
  obtain ⟨e, f, t, he, -⟩ := exists_sl2_of_root α
  exact IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t) ⟨hv0, hκ _, hv α hα e he⟩

variable [IsAlgClosed K] [IsIrreducible K L M]

/-- **Equivariant polynomial maps with independent values.**  Independent vectors of a
finite-dimensional module, with the highest weight `κ` of an irreducible module `M`, give
equivariant multilinear maps to the linear maps from `M` whose values at the sum of the simple root
vectors and the highest weight vector are independent. -/
theorem exists_equivariant_linearIndependent (hv0 : v ≠ 0)
    (hv : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hκ : ∀ h : H, ⁅(h : L), v⁆ = κ h • v)
    {V : Type u} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] {r : ℕ} {w : Fin r → V} (hw : LinearIndependent K w)
    (hwκ : ∀ j, ∀ h : H, ⁅(h : L), w j⁆ = κ h • w j)
    {e : L} {c : H.root → L} (hc : ∀ i ∈ b.support, c i ∈ rootSpace H (i.1 : H → K) ∧ c i ≠ 0)
    (he : e = ∑ i ∈ b.support, c i) :
    ∃ (m : Fin r → ℕ) (Φ : ∀ j, MultilinearMap K (fun _ : Fin (m j) => L) (M →ₗ[K] V)),
      (∀ j (y : L) x u, ⁅y, Φ j x u⁆ = ∑ i, Φ j (Function.update x i ⁅y, x i⁆) u + Φ j x ⁅y, u⁆) ∧
      LinearIndependent K fun j => Φ j (fun _ => e) v := by
  obtain ⟨J, _, _, x, ξ, hξ, hxJ, hx⟩ := exists_basis_gradedPart (principalElement b) {n | 0 < n}
  have hdeg (i : H.root) (hi : i ∈ b.support) : (rootSystem H).root i (principalElement b) = 1 := by
    rw [root_principalElement, b.height_one_of_mem_support hi, Int.cast_one]
  have he' : e ∈ Submodule.span K (Set.range x) := by
    rw [hxJ, he]
    exact Submodule.sum_mem _ fun i hi => mem_gradedPart_of_mem_rootSpace (n := 1)
      ((hdeg i hi).trans Int.cast_one.symm) one_pos (hc i hi).1
  have heθ : ⁅(principalElement b : L), e⁆ = e := by
    rw [he, lie_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [lie_principalElement (hc i hi).1, b.height_one_of_mem_support hi, Int.cast_one, one_smul]
  obtain ⟨m, u, hu, h0, hind⟩ := exists_linearIndependent_pow (E := toEnd K L V e)
    (h := toEnd K L V (principalElement b : L)) (a := κ (principalElement b)) (fun μ u hu => by
      simp only [toEnd_apply_apply] at hu ⊢
      rw [leibniz_lie, heθ, hu, lie_smul, add_smul, one_smul, add_comm]) hw fun j => hwκ j _
  have huκ (j : Fin r) : ∀ h : H, ⁅(h : L), u j⁆ = κ h • u j :=
    mem_weightPart.1 (Submodule.span_le.2
      (Set.range_subset_iff.2 fun i => mem_weightPart.2 (hwκ i)) (hu j))
  choose φ hφ hφe using fun j => exists_linearMap_of_pow_eq_zero hξ hxJ hc he (huκ j) (h0 j)
  choose Φ hΦ hΦe using fun j => exists_multilinearMap_of_isTwisted_pos hξ hxJ (fun j => by
    obtain ⟨h0, -⟩ | ⟨α, ⟨n, hn, hα⟩, hxα⟩ := hx j
    · exact (lt_irrefl (0 : ℤ) h0).elim
    · rw [root_principalElement, Int.cast_inj] at hα
      exact ⟨α, b.isPos_iff.2 (hα ▸ hn), hxα⟩) (isDominantWeight_of_primitive hv0 hv hκ) (hφ j)
  choose Ψ hΨ hΨv using fun j => exists_equivariant_of_semiinvariant hv0 hv hκ (Φ j) (hΦ j)
  refine ⟨m, Ψ, hΨ, ?_⟩
  simpa only [hΨv, hΦe _ _ he', hφe] using hind

end Irreducible

variable [IsAlgClosed K]

/-- **Equivariant polynomial maps with given eigenvalues.**  A polynomial on the Cartan subalgebra
that is invariant under the simple reflections that fix the highest weight of an irreducible module
gives an equivariant multilinear map to its endomorphisms, for which the highest weight vector is an
eigenvector at the positive Borel subalgebra, with the values of the polynomial as eigenvalues. -/
theorem exists_equivariant_of_invariant {M : Type u} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] [IsIrreducible K L M] {v : M}
    (hv0 : v ≠ 0) (hv : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, v⁆ = 0)
    (hκ : ∀ h : H, ⁅(h : L), v⁆ = κ h • v) {n : ℕ} (f : MultilinearMap K (fun _ : Fin n => H) K)
    (hf : ∀ i ∈ b.support, κ (coroot i.1) = 0 → ∀ h : H,
      (f fun _ => (rootSystem H).coreflection i h) = f fun _ => h) :
    ∃ Φ : MultilinearMap K (fun _ : Fin n => L) (M →ₗ[K] M),
      (∀ (y : L) x u, ⁅y, Φ x u⁆ = ∑ i, Φ (Function.update x i ⁅y, x i⁆) u + Φ x ⁅y, u⁆) ∧
      ∀ h : H, ∀ y ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n},
        Φ (fun _ => (h : L) + y) v = (f fun _ => h) • v := by
  classical
  obtain ⟨θ, hθ0⟩ := exists_forall_root_apply_eq b fun i => if κ (coroot i.1) = 0 then 0 else 1
  have hθ (i : H.root) (hi : i ∈ b.support) :
      (rootSystem H).root i θ = 0 ∨ (rootSystem H).root i θ = 1 := by
    rw [hθ0 i hi]; split_ifs <;> simp
  have hθκ (i : H.root) (hi : i ∈ b.support) :
      (rootSystem H).root i θ = 0 ↔ κ (coroot i.1) = 0 := by
    rw [hθ0 i hi]; split_ifs with h <;> simp [h]
  have hnat (i : H.root) (hi : i ∈ b.support) : ∃ n : ℕ, (rootSystem H).root i θ = n :=
    (hθ i hi).elim (fun h => ⟨0, h.trans Nat.cast_zero.symm⟩)
      fun h => ⟨1, h.trans Nat.cast_one.symm⟩
  obtain ⟨φ, hφ, hφf⟩ := exists_invariant_form b hθ f fun i hi h => hf i hi ((hθκ i hi).1 h)
  obtain ⟨J, _, _, x, ξ, hξ, hxJ, hx⟩ := exists_basis_gradedPart θ {n | 0 ≤ n}
  replace hxJ : Submodule.span K (Set.range x) = (parabolic (K := K) (θ : L)).toSubmodule := hxJ
  have hvz {z : L} (hz : z ∈ parabolic (K := K) (θ : L)) : ⁅z, v⁆ = cartanForm κ z • v :=
    lie_eq_cartanForm_smul hnat (fun i hi => (hθκ i hi).1)
      (isLocallyFinite_of_finiteDimensional b θ M) (mem_weightPart.2 hκ) hv hz
  have hxp (j : J) : x j ∈ parabolic (K := K) (θ : L) := hxJ.le (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨ψ, hψ, hψy⟩ := exists_linearMap_of_multilinear hξ
    ((LinearMap.toSpanSingleton K M v).compMultilinearMap φ) (parabolic (θ : L)) (cartanForm κ)
    (fun z hz j => hxJ.ge ((parabolic (θ : L)).lie_mem hz (hxp j))) fun z hz y hy => by
      have h := hφ z hz y fun i => hxJ.le (hy i)
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.toSpanSingleton_apply, lie_smul,
        ← Finset.sum_smul, h, zero_smul, zero_add, hvz hz]
      exact smul_comm _ _ _
  have hx' (j : J) : (∃ h : H, x j = h) ∨
      ∃ α : H.root, (∃ m : ℕ, (rootSystem H).root α θ = m) ∧ x j ∈ rootSpace H (α.1 : H → K) := by
    obtain ⟨-, h⟩ | ⟨α, ⟨m, hm, hα⟩, hxα⟩ := hx j
    · exact Or.inl h
    · lift m to ℕ using hm
      exact Or.inr ⟨α, ⟨m, by simpa using hα⟩, hxα⟩
  obtain ⟨Φ, hΦ, hΦy⟩ := exists_multilinearMap_of_isTwisted hξ hxJ hx' hθ hθκ
    (isDominantWeight_of_primitive hv0 hv hκ) hψ
  have hle := parabolic_principalElement_le (b := b) hnat
  obtain ⟨Ψ, hΨ, hΨv⟩ := exists_equivariant_of_semiinvariant hv0 hv hκ Φ fun z hz => hΦ z (hle hz)
  refine ⟨(n.factorial : K)⁻¹ • Ψ, fun y x u => ?_, fun h y hy => ?_⟩
  · simp only [smul_apply, LinearMap.smul_apply, lie_smul, hΨ, smul_add,
      Finset.smul_sum]
  · have hm : (h : L) + y ∈ Submodule.span K (Set.range x) := hxJ.ge <|
      add_mem (coe_mem_parabolic h) (hle ((biSup_mono fun (n : ℤ) (hn : 0 < n) => hn.le :
        gradedPart (K := K) (principalElement b : L) {n | 0 < n} ≤ gradedPart _ {n | 0 ≤ n}) hy))
    rw [smul_apply, LinearMap.smul_apply, hΨv, hΦy _ hm, hψy _ hm,
      ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero),
      LinearMap.compMultilinearMap_apply, LinearMap.toSpanSingleton_apply, hφf h y hy]

end FurtherTheory.GinzburgKazhdan.Generation
