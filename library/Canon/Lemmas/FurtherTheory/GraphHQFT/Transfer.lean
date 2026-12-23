/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Linear maps of correspondences

A correspondence between two sets whose elements have weights gives a linear map between the free
modules on the sets.

## Main definitions

* `FurtherTheory.GraphHQFT.transfer`: the linear map.

## Main results

* `FurtherTheory.GraphHQFT.transfer_comp`, `FurtherTheory.GraphHQFT.transfer_prod`: the maps of
  composites and of products.
-/

open Function
open scoped TensorProduct

universe w

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {A A' A'' B B' Q : Type*}

/-- The linear map of a correspondence `A ← B → A'` between sets whose elements have weights `v`:
the coefficient of `s b` is multiplied by `v b` and added to that of `t b`. -/
def transfer (s : B → A) (t : B → A') (v : B → k) : (A →₀ k) →ₗ[k] (A' →₀ k) :=
  ∑ᶠ b, v b • Finsupp.lsingle (t b) ∘ₗ Finsupp.lapply (s b)

theorem transfer_apply [Fintype B] (s : B → A) (t : B → A') (v : B → k) (f : A →₀ k) :
    transfer s t v f = ∑ b, Finsupp.single (t b) (v b * f (s b)) := by
  rw [transfer, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by simp

/-- Correspondences that are identified have the same map. -/
theorem transfer_congr {s : B → A} {t : B → A'} {v : B → k} {s' : B' → A} {t' : B' → A'}
    {v' : B' → k} (e : B ≃ B') (hs : ∀ b, s' (e b) = s b) (ht : ∀ b, t' (e b) = t b)
    (hv : ∀ b, v' (e b) = v b) : transfer s t v = transfer s' t' v' := by
  rw [transfer, transfer, ← finsum_comp_equiv e]
  exact finsum_congr fun b => by rw [hs, ht, hv]

/-- The map of a bijection with itself is the identity. -/
theorem transfer_self [Finite B] {s : B → A} (hs : Bijective s) :
    transfer s s (fun _ => (1 : k)) = .id := by
  have := Fintype.ofFinite B
  have := Fintype.ofBijective s hs
  refine LinearMap.ext fun f => ?_
  rw [transfer_apply]
  simp only [one_mul]
  exact (hs.sum_comp fun a => Finsupp.single a (f a)).trans (Finsupp.univ_sum_single f)

/-- The map of a composite correspondence is the composite of the maps. -/
theorem transfer_comp [Finite B] [Finite B'] {s : B → A} {t : B → A'} {v : B → k} {s' : B' → A'}
    {t' : B' → A''} {v' : B' → k} {s'' : Q → A} {t'' : Q → A''} {v'' : Q → k} (p : Q → B × B')
    (hp : Injective p) (hr : ∀ b b', (b, b') ∈ Set.range p ↔ t b = s' b')
    (hs : ∀ q, s'' q = s (p q).1) (ht : ∀ q, t'' q = t' (p q).2)
    (hv : ∀ q, v'' q = v (p q).1 * v' (p q).2) :
    transfer s'' t'' v'' = transfer s' t' v' ∘ₗ transfer s t v := by
  classical
  have := Fintype.ofFinite B
  have := Fintype.ofFinite B'
  have := Finite.of_injective p hp
  have := Fintype.ofFinite Q
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, transfer_apply, transfer_apply, transfer_apply]
  simp only [Finsupp.finsetSum_apply, Finset.mul_sum, Finsupp.single_finsetSum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective p hp _ _ (fun b hb => ?_) fun q => ?_
  · rw [Finsupp.single_eq_of_ne, mul_zero, Finsupp.single_zero]
    exact fun h => hb ((hr _ _).2 h.symm)
  · rw [(hr _ _).1 ⟨q, rfl⟩, Finsupp.single_eq_same, hs, ht, hv]
    congr 1
    ring

/-- The map of a product of correspondences is the tensor product of the maps. -/
theorem transfer_prod {A₁ A₂ B₁ B₂ A₁' A₂' : Type*} [Finite B₁] [Finite B₂] {s₁ : B₁ → A₁}
    {s₂ : B₂ → A₂} {t₁ : B₁ → A₁'} {t₂ : B₂ → A₂'} {v₁ : B₁ → k} {v₂ : B₂ → k} {s : B → A}
    {t : B → A'} {v : B → k} (a : A ≃ A₁ × A₂) (a' : A' ≃ A₁' × A₂') (b : B ≃ B₁ × B₂)
    (hs : ∀ q, a (s q) = (s₁ (b q).1, s₂ (b q).2)) (ht : ∀ q, a' (t q) = (t₁ (b q).1, t₂ (b q).2))
    (hv : ∀ q, v q = v₁ (b q).1 * v₂ (b q).2) :
    (Finsupp.domLCongr a' ≪≫ₗ (finsuppTensorFinsupp' k _ _).symm).toLinearMap ∘ₗ transfer s t v =
      TensorProduct.map (transfer s₁ t₁ v₁) (transfer s₂ t₂ v₂) ∘ₗ
        (Finsupp.domLCongr a ≪≫ₗ (finsuppTensorFinsupp' k _ _).symm).toLinearMap := by
  classical
  have := Fintype.ofFinite B₁
  have := Fintype.ofFinite B₂
  have := Fintype.ofEquiv _ b.symm
  refine Finsupp.lhom_ext fun x r => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, map_sum, transfer_apply, ht]
  rw [finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, TensorProduct.map_tmul, transfer_apply,
    transfer_apply, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv b _ _ fun q => ?_
  rw [← finsuppTensorFinsupp'_symm_single_mul k _ _ (_, _)]
  congr 2
  have hx : x = s q ↔ (a x).1 = s₁ (b q).1 ∧ (a x).2 = s₂ (b q).2 := by
    rw [← a.injective.eq_iff, hs, Prod.ext_iff]
  simp only [Finsupp.single_apply, hx, hv]
  split_ifs <;> simp_all [mul_assoc]

end FurtherTheory.GraphHQFT

end
