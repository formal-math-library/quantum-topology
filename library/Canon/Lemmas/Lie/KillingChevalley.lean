/-
Chevalley generators of a semisimple Lie algebra, normalised by the Killing form.
-/
import Canon.Lemmas.Checks.LieRootBase
import Canon.Lemmas.Lie.BasisProd
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis

/-!
# Chevalley generators and the Killing form

In a semisimple Lie algebra with simple roots `α i` the Chevalley generators are the root vectors
`e i` of `α i` and `f i` of `-α i` whose product under the Killing form is `2 / (α i, α i)`.  That
such root vectors form `sl₂`-triples, commute for different roots and generate the algebra is a
theorem.

## Main results

* `LieSubalgebra.IsRootBase.exists_isChevalleyGenerators`: Chevalley generators exist.
* `LieSubalgebra.isChevalleyGenerators_iff_killingForm_eq`: the normalisation by the Killing form.
-/

open LieModule LieAlgebra LieAlgebra.IsKilling

namespace LieSubalgebra

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} {ι : Type*} [Fintype ι] {α : ι → Module.Dual K H}
  {e f : ι → L}

omit [FiniteDimensional K L] in
/-- Chevalley generators may be multiplied by scalars with product one. -/
theorem IsChevalleyGenerators.smul (h : H.IsChevalleyGenerators α e f) {c d : ι → K}
    (hcd : ∀ i, c i * d i = 1) :
    H.IsChevalleyGenerators α (fun i => c i • e i) fun i => d i • f i := by
  obtain ⟨hα, h1, h2, h3⟩ := h
  have hdc (i) : d i * c i = 1 := mul_comm (d i) (c i) ▸ hcd i
  have hl (i) : ⁅c i • e i, d i • f i⁆ = ⁅e i, f i⁆ := by
    rw [smul_lie, lie_smul, smul_smul, hcd, one_smul]
  refine ⟨hα, fun i => ?_, fun i j hij => by rw [smul_lie, lie_smul, h2 i j hij, smul_zero,
    smul_zero], eq_top_iff.2 (h3 ▸ lieSpan_le.2 ?_)⟩
  · obtain ⟨hH, ht, hx⟩ := h1 i
    refine ⟨(hl i).symm ▸ hH, (hl i).symm ▸ ⟨ht.h_ne_zero, hl i, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
    · rw [lie_smul, ht.lie_h_e_nsmul, smul_comm]
    · rw [lie_smul, ht.lie_h_f_nsmul, smul_neg, smul_comm]
    · rw [lie_smul, (hx x).1, smul_comm]
    · rw [lie_smul, (hx x).2, smul_neg, smul_comm]
  · rintro _ ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact subset_lieSpan (.inl (.inl hx))
    · rw [← one_smul K (e i), ← hdc i, mul_smul]
      exact LieSubalgebra.smul_mem _ _ (subset_lieSpan (.inl (.inr ⟨i, rfl⟩)))
    · rw [← one_smul K (f i), ← hcd i, mul_smul]
      exact LieSubalgebra.smul_mem _ _ (subset_lieSpan (.inr ⟨i, rfl⟩))

variable [IsKilling K L] [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A semisimple Lie algebra has Chevalley generators for all simple roots. -/
theorem IsRootBase.exists_isChevalleyGenerators (hα : H.IsRootBase α) :
    ∃ e f, H.IsChevalleyGenerators α e f := by
  obtain ⟨hinj, b, hb⟩ := isRootBase_iff_exists_rootSystem_base.1 hα
  obtain ⟨B, hA, hB⟩ := exists_basis_cartanMatrix_coroot b
  have hB' (s : b.support) : B.baseSupp s = (rootSystem H).root s := B.corootBasis.ext fun j => by
    have h : B.h' j = coroot ((j : H.root) : Weight K H L) := Subtype.ext (hB j)
    rw [B.corootBasis_apply, B.baseSupp_apply_h', hA, h]
    exact b.algebraMap_cartanMatrixIn_apply ℤ s j
  have (i : ι) : ∃ s : b.support, (rootSystem H).root s = α i := by
    obtain ⟨s, hs, h⟩ := hb ▸ Set.mem_range_self (f := α) i
    exact ⟨⟨s, hs⟩, h⟩
  choose σ hσ using this
  have hσ' : Function.Surjective σ := fun s => by
    obtain ⟨i, hi⟩ : (rootSystem H).root s ∈ Set.range α := hb ▸ ⟨s, s.2, rfl⟩
    exact ⟨i, Subtype.ext ((rootSystem H).root.injective ((hσ i).trans hi))⟩
  obtain ⟨-, h1, h2, h3⟩ := B.isChevalleyGenerators
  refine ⟨B.e ∘ σ, B.f ∘ σ, hα, fun i => ⟨(h1 (σ i)).1, (h1 (σ i)).2.1, fun x => ?_⟩,
    fun i j hij => h2 _ _ fun h => hij (hinj ?_), ?_⟩
  · rw [← hσ, ← hB']
    exact (h1 (σ i)).2.2 x
  · rw [← hσ, ← hσ, h]
  · rwa [hσ'.range_comp, hσ'.range_comp]

/-- **Chevalley generators** for simple roots `α i` of a semisimple Lie algebra are the root vectors
`e i` of `α i` and `f i` of `-α i` with product `2 / (α i, α i)` for the Killing form. -/
theorem isChevalleyGenerators_iff_killingForm_eq (hα : H.IsRootBase α) :
    H.IsChevalleyGenerators α e f ↔ ∀ i, e i ∈ rootSpace H (α i) ∧ f i ∈ rootSpace H (-α i) ∧
      killingForm K L (e i) (f i) = 2 / α i ((cartanEquivDual H).symm (α i)) := by
  have hr (i) : ∃ r : H.root, (rootSystem H).root r = α i :=
    isRootOf_top_iff_mem_range.1 (hα.2.1 i)
  choose r hr using hr
  have key {e f : ι → L} (h : H.IsChevalleyGenerators α e f) (i : ι) :
      e i ∈ rootSpace H (α i) ∧ f i ∈ rootSpace H (-α i) ∧
        killingForm K L (e i) (f i) = 2 / α i ((cartanEquivDual H).symm (α i)) := by
    obtain ⟨hH, ht, hx⟩ := h.2.1 i
    have he : e i ∈ rootSpace H (α i) := weightSpace_le_genWeightSpace L _
      ((mem_weightSpace ..).2 fun x => (hx x).1)
    have hf : f i ∈ rootSpace H (-α i) := weightSpace_le_genWeightSpace L _
      ((mem_weightSpace ..).2 fun x => (hx x).2.trans (neg_smul ..).symm)
    have h1 : ⁅e i, f i⁆ = killingForm K L (e i) (f i) • ((cartanEquivDual H).symm (α i) : L) := by
      rw [← hr i] at he hf ⊢
      exact lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
    have h2 : α i ⟨⁅e i, f i⁆, hH⟩ = 2 := smul_left_injective K ht.e_ne_zero
      ((hx ⟨_, hH⟩).1.symm.trans (ht.lie_h_e_nsmul.trans (ofNat_smul_eq_nsmul K 2 (e i)).symm))
    rw [show (⟨⁅e i, f i⁆, hH⟩ : H) = killingForm K L (e i) (f i) • (cartanEquivDual H).symm (α i)
      from Subtype.ext h1, map_smul, smul_eq_mul] at h2
    exact ⟨he, hf, eq_div_of_mul_eq (fun h0 => by simp [h0] at h2) h2⟩
  refine ⟨key, fun h => ?_⟩
  obtain ⟨e', f', h'⟩ := hα.exists_isChevalleyGenerators
  have h0 (i) : (((r i : Weight K H L) : H → K)) = α i := congrArg DFunLike.coe (hr i)
  have h1 (i) : ((-(r i : Weight K H L) : Weight K H L) : H → K) = -α i := by
    rw [Weight.coe_neg, h0]
  have he (i) : ∃ c : K, c • e' i = e i :=
    exists_smul_eq_of_mem_rootSpace (isNonZero_coe_root (r i)) (h0 i ▸ (key h' i).1)
      (h'.2.1 i).2.1.e_ne_zero (h0 i ▸ (h i).1)
  have hf (i) : ∃ d : K, d • f' i = f i :=
    exists_smul_eq_of_mem_rootSpace (isNonZero_coe_root (r i)).neg (h1 i ▸ (key h' i).2.1)
      (h'.2.1 i).2.1.f_ne_zero (h1 i ▸ (h i).2.1)
  choose c hc using he
  choose d hd using hf
  obtain rfl : (fun i => c i • e' i) = e := funext hc
  obtain rfl : (fun i => d i • f' i) = f := funext hd
  refine h'.smul fun i => ?_
  have h2 := (h i).2.2
  have h3 := root_apply_cartanEquivDual_symm_ne_zero (isNonZero_coe_root (r i))
  rw [h0, show Weight.toLinear K H L (r i) = α i from hr i] at h3
  rw [map_smul, map_smul, LinearMap.smul_apply, ← (key h' i).2.2, smul_smul, smul_eq_mul,
    (key h' i).2.2, mul_comm (d i)] at h2
  exact mul_right_cancel₀ (div_ne_zero two_ne_zero h3) (h2.trans (one_mul _).symm)

end LieSubalgebra
