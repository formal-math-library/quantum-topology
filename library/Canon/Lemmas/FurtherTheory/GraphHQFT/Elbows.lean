/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Spaces with elbows are finite-dimensional

## Main results

* `FurtherTheory.GraphHQFT.finite_of_elbows`: a space has finite dimension if its identity passes
  through two elbows.
-/

open scoped TensorProduct

universe w

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k]

/-- A space is finite-dimensional if its identity passes through two elbows. -/
theorem finite_of_elbows {V A B V' Mid P Q U V'' : Type w} [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup V'] [Module k V']
    [AddCommGroup Mid] [Module k Mid] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup U] [Module k U] [AddCommGroup V''] [Module k V'']
    (D₁ : P ≃ₗ[k] A ⊗[k] B) (D₂ : Mid ≃ₗ[k] P ⊗[k] V') (E₁ : Q ≃ₗ[k] B ⊗[k] V')
    (E₂ : Mid ≃ₗ[k] A ⊗[k] Q)
    (h : D₂ ≪≫ₗ TensorProduct.congr D₁ (.refl k V') ≪≫ₗ TensorProduct.assoc k A B V' =
      E₂ ≪≫ₗ TensorProduct.congr (.refl k A) E₁)
    (f : V →ₗ[k] Mid) (s : V → A) (v : Q) (hf : ∀ y, E₂ (f y) = s y ⊗ₜ v)
    (g : Mid →ₗ[k] V) (d : V ≃ₗ[k] U ⊗[k] V'') (p : P →ₗ[k] U) (r : V' →ₗ[k] V'')
    (hg : ∀ w, d (g w) = TensorProduct.map p r (D₂ w)) (u : U ≃ₗ[k] k) (hgf : ∀ y, g (f y) = y) :
    Module.Finite k V := by
  classical
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset (E₁ v)
  refine ⟨⟨t.image fun b => d.symm (u.symm 1 ⊗ₜ r b.2), eq_top_iff.2 fun y _ => ?_⟩⟩
  have h₁ : D₂ (f y) = ∑ b ∈ t, D₁.symm (s y ⊗ₜ b.1) ⊗ₜ b.2 := by
    apply (TensorProduct.congr D₁ (.refl k V')).injective
    apply (TensorProduct.assoc k A B V').injective
    refine (LinearEquiv.congr_fun h (f y)).trans ?_
    simp [hf, ht, TensorProduct.tmul_sum]
  have h₂ : y = ∑ b ∈ t, u (p (D₁.symm (s y ⊗ₜ b.1))) • d.symm (u.symm 1 ⊗ₜ r b.2) := by
    apply d.injective
    conv_lhs => rw [← hgf y, hg, h₁]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [TensorProduct.map_tmul, map_smul, LinearEquiv.apply_symm_apply, TensorProduct.smul_tmul']
    congr 1
    apply u.injective
    simp
  rw [h₂]
  exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb)))

end FurtherTheory.GraphHQFT
