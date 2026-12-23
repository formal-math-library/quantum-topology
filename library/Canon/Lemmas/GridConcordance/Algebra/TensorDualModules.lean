/-
Tensor products and duals of filtered complexes as tensor products and duals of modules.
-/
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tensor products and duals as modules

The tensor product of two filtered complexes is the tensor product of their modules, with the
differential `d ⊗ 1 + 1 ⊗ d` and the levels spanned by the products of levels with the same sum;
the dual is the module of functionals, with the transposed differential and with the annihilators
of the levels as levels.

## Main results

* `GridConcordance.FilteredComplex.d_tensor_eq_map_add_map`,
  `GridConcordance.FilteredComplex.filtration_tensor_eq_iSup`: the tensor product.
* `GridConcordance.FilteredComplex.exists_linearEquiv_dual`: the dual.
-/

namespace GridConcordance.FilteredComplex

open TensorProduct Finsupp

/-- The differential of the tensor product is `d ⊗ 1 + 1 ⊗ d` on the tensor product of modules. -/
theorem d_tensor_eq_map_add_map (C C' : FilteredComplex)
    (x : (C.Generator →₀ ZMod 2) ⊗[ZMod 2] (C'.Generator →₀ ZMod 2)) :
    (C.tensor C').d (finsuppTensorFinsupp' (ZMod 2) C.Generator C'.Generator x) =
      finsuppTensorFinsupp' (ZMod 2) C.Generator C'.Generator
        (TensorProduct.map C.d LinearMap.id x + TensorProduct.map LinearMap.id C'.d x) := by
  change C.tensorD C' _ = _
  rw [← tensorBoundary_eq_tensorD]
  simp [tensorBoundary, tensorMap]

/-- Level `m` of the tensor product is spanned by the products of levels summing to `m`. -/
theorem filtration_tensor_eq_iSup (C C' : FilteredComplex) (m : ℤ) :
    (C.tensor C').filtration m = ⨆ k : ℤ, (Submodule.map₂ (TensorProduct.mk (ZMod 2) _ _)
      (C.filtration k) (C'.filtration (m - k))).map
        (finsuppTensorFinsupp' (ZMod 2) C.Generator C'.Generator).toLinearMap := by
  change supported (ZMod 2) (ZMod 2)
    {p : C.Generator × C'.Generator | C.level p.1 + C'.level p.2 ≤ m} = _
  refine le_antisymm ?_ (iSup_le fun k => ?_)
  · rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, h, rfl⟩
    refine Submodule.mem_iSup_of_mem (C.level x) ⟨single x 1 ⊗ₜ single y 1,
      Submodule.apply_mem_map₂ _ (single_mem_supported _ _
        (show C.level x ≤ C.level x from le_rfl))
        (single_mem_supported _ _ (show C'.level y ≤ m - C.level x by
          have h' : C.level x + C'.level y ≤ m := h
          omega)), ?_⟩
    simp [finsuppTensorFinsupp'_single_tmul_single]
  · rw [filtration, filtration, supported_eq_span_single,
      supported_eq_span_single, supported_eq_span_single, Submodule.map₂_span_span,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    have hx' : C.level x ≤ k := hx
    have hy' : C'.level y ≤ m - k := hy
    simp only [TensorProduct.mk_apply, LinearEquiv.coe_coe,
      finsuppTensorFinsupp'_single_tmul_single,
      mul_one]
    refine Submodule.subset_span ⟨(x, y), ?_, rfl⟩
    show C.level x + C'.level y ≤ m
    omega

/-- The dual is the module of functionals with the transposed differential. -/
theorem exists_linearEquiv_dual (C : FilteredComplex) :
    ∃ Φ : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C.Generator →₀ ZMod 2),
      (∀ φ, Φ (C.dualD φ) = C.d.dualMap (Φ φ)) ∧
      (∀ (m : ℤ) (φ : C.Generator →₀ ZMod 2), φ ∈ C.dual.filtration m ↔
        Φ φ ∈ (C.filtration (-m - 1)).dualAnnihilator) ∧
      ∀ (e : ℤ) (φ : C.Generator →₀ ZMod 2), φ ∈ C.dual.grading e ↔
        ∀ j ≠ -e, Φ φ ∈ (C.grading j).dualAnnihilator := by
  classical
  have := Fintype.ofFinite C.Generator
  let Φ : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C.Generator →₀ ZMod 2) :=
    (linearEquivFunOnFinite (ZMod 2) (ZMod 2) C.Generator).trans
      (llift (ZMod 2) (ZMod 2) (ZMod 2) C.Generator)
  have hΦ : ∀ φ x, Φ φ (single x 1) = φ x := fun φ x => by simp [Φ]
  refine ⟨Φ, fun φ => lhom_ext' fun x => LinearMap.ext_ring ?_, fun m φ => ?_, fun e φ => ?_⟩
  · simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.dualMap_apply, hΦ, C.dualD_apply]
    conv_rhs => rw [← univ_sum_single (C.d (single x 1)), map_sum]
    rw [sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← smul_single_one y (C.d (single x 1) y), map_smul, hΦ, smul_eq_mul, mul_comm]
  · rw [Submodule.mem_dualAnnihilator]
    refine ⟨fun h w hw => ?_, fun h x hx => ?_⟩
    · rw [← univ_sum_single w, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← smul_single_one, map_smul, show Φ φ (single x 1) = φ x from hΦ φ x,
        smul_eq_mul]
      by_cases hs : φ x = 0
      · rw [hs, mul_zero]
      suffices hw0 : w x = 0 by rw [hw0, zero_mul]
      refine notMem_support_iff.1 fun hx => ?_
      have h1 : -C.level x ≤ m := h (mem_support_iff.2 hs)
      have h2 : C.level x ≤ -m - 1 := hw hx
      omega
    · change -C.level x ≤ m
      by_contra hlt
      refine mem_support_iff.1 hx (hΦ φ x ▸ h _ (single_mem_supported _ _ ?_))
      show C.level x ≤ -m - 1
      omega
  · simp only [Submodule.mem_dualAnnihilator]
    refine ⟨fun h j hj w hw => ?_, fun h x hx => ?_⟩
    · rw [← univ_sum_single w, map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← smul_single_one, map_smul, show Φ φ (single x 1) = φ x from hΦ φ x,
        smul_eq_mul]
      by_cases hs : φ x = 0
      · rw [hs, mul_zero]
      suffices hw0 : w x = 0 by rw [hw0, zero_mul]
      refine notMem_support_iff.1 fun hx => ?_
      have h1 : -C.maslov x = e := h (mem_support_iff.2 hs)
      have h2 : C.maslov x = j := hw hx
      omega
    · change -C.maslov x = e
      by_contra hne
      refine mem_support_iff.1 hx
        (hΦ φ x ▸ h (C.maslov x) (by omega) _ (single_mem_supported _ _ ?_))
      exact rfl

end GridConcordance.FilteredComplex
