/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelClasses
import Canon.Lemmas.KTheory.FHT.Normalization
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Ranks of the Verlinde rings of products

The classes of the weights of level `k` are a basis of the Verlinde ring of a product of simple
factors.  So the ring of a power has the rank of the tensor power of the ring of one factor, and a
surjective map from the tensor power to it is bijective.

## Main results

* `Verlinde.exists_basis_levelClass`: the basis.
* `FurtherProofs.PushForward.bijective_of_surjective`: a surjective map from the tensor power.
-/

open QuantumGroup Module
open scoped TensorProduct

noncomputable section

namespace Verlinde

open AlcoveComplex

section product

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {k : J → ℕ}

/-- **The classes of level `k` are a basis of the Verlinde ring.** -/
theorem exists_basis_levelClass (hC : ∀ j, (C j).IsSimple) :
    ∃ b : Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k),
      ∀ x, b x = levelClass C k x := by
  let v : (∀ j, {x // x ∈ levelWeights (C j) (k j)}) → ((∀ j, I j → ℤ) →₀ ℤ) :=
    fun x => Finsupp.single ((fun j => (x j).1) + productRho C) 1
  have hv : LinearIndependent ℤ v :=
    (Finsupp.basisSingleOne (R := ℤ)).linearIndependent.comp
      (fun x : ∀ j, {x // x ∈ levelWeights (C j) (k j)} => (fun j => (x j).1) + productRho C)
      fun x x' h => funext fun j => Subtype.ext (congrFun (add_right_cancel h) j)
  have hdis : Disjoint (Submodule.span ℤ (Set.range v)) (LinearMap.ker (valueMap C k)) := by
    refine Submodule.disjoint_def.2 fun f hf hf0 => eq_zero_of_valueMap_eq_zero hC ?_ hf0
    refine Submodule.span_le.2 ?_ hf
    rintro _ ⟨x, rfl⟩
    refine Finsupp.single_mem_supported ℤ _ fun j => ?_
    have h := (mem_levelWeights_iff_forall_wallValue_pos hC j _).1 (x j).2
    exact ⟨fun i => h (some i), sub_pos.1 (h none)⟩
  have hli : LinearIndependent ℤ (levelClass C k) := by
    have h := hv.map hdis
    rw [show ⇑(valueMap C k) ∘ v =
      (productRing C k).subtype.toAddMonoidHom.toIntLinearMap ∘ levelClass C k from
        funext fun x => valueMap_single_add_rho hC fun j => (x j).1] at h
    exact LinearIndependent.of_comp _ h
  refine ⟨Basis.mk hli ?_, fun x => Basis.mk_apply _ _ x⟩
  rw [← AddSubgroup.toIntSubmodule_closure, closure_range_levelClass hC]
  exact fun _ _ => trivial

/-- The Verlinde ring of a product of simple factors is free, with the weights of level `k` as
indices of a basis. -/
theorem nonempty_basis_productRing (hC : ∀ j, (C j).IsFiniteType)
    (hI : ∀ j, (C j).IsIndecomposable) :
    Nonempty (Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k)) := by
  choose C' m hm hs using fun j => CartanDatum.exists_isMultiple_isSimple (hC j) (hI j)
  obtain ⟨Ψ, -⟩ := exists_ringEquiv_of_isMultiple hm k
  obtain ⟨b, -⟩ := exists_basis_levelClass (k := k) hs
  exact ⟨(b.map Ψ.symm.toAddEquiv.toIntLinearEquiv).reindex (Equiv.piCongrRight fun j =>
    Equiv.subtypeEquivRight fun x => by rw [(hm j).levelWeights_eq])⟩

end product

/-- The Verlinde ring of one simple factor is free, with the weights of level `k` as indices of a
basis. -/
theorem nonempty_basis_ring {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (k : ℕ) :
    Nonempty (Basis {x // x ∈ levelWeights C k} ℤ (ring C k)) := by
  obtain ⟨b⟩ := nonempty_basis_productRing (C := fun _ : Unit => C) (k := fun _ => k)
    (fun _ => hC) fun _ => hI
  let e : ring C k ≃+ productRing (fun _ : Unit => C) fun _ => k :=
    { toFun := fun g => ⟨familyFunction C k g.1, (mem_ring_iff_mem_productRing g.1).1 g.2⟩
      invFun := fun u => ⟨fun σ => u.1 fun _ => σ, (mem_ring_iff_mem_productRing _).2 u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨(b.map e.symm.toIntLinearEquiv).reindex (Equiv.funUnique Unit _)⟩

end Verlinde

namespace FurtherProofs.PushForward

/-- **Ranks.**  A surjective map from the tensor power of the Verlinde ring to the ring of a power
is bijective. -/
theorem bijective_of_surjective {N : ℕ} {C : CartanDatum (Fin N)} (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) {h k : ℕ} {A M : Type*} [AddCommGroup A] [AddCommGroup M]
    (Φ : Verlinde.ring C h ≃+ A)
    (Θ : Verlinde.productRing (fun _ : Fin k => C) (fun _ => h) ≃+ M)
    (Ψ : (⨂[ℤ]^k A) →ₗ[ℤ] M) (hΨ : Function.Surjective Ψ) : Function.Bijective Ψ := by
  obtain ⟨a⟩ := Verlinde.nonempty_basis_ring hC hI h
  obtain ⟨b⟩ := Verlinde.nonempty_basis_productRing (C := fun _ : Fin k => C) (k := fun _ => h)
    (fun _ => hC) fun _ => hI
  let a' : Basis (Fin k → {x // x ∈ Verlinde.levelWeights C h}) ℤ (⨂[ℤ]^k A) :=
    Basis.piTensorProduct fun _ => a.map Φ.toIntLinearEquiv
  let e : M ≃ₗ[ℤ] ⨂[ℤ]^k A := (b.map Θ.toIntLinearEquiv).equiv a' (Equiv.refl _)
  have := Module.Finite.of_basis a'
  have h : Function.Injective (e.toLinearMap ∘ₗ Ψ) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (e.surjective.comp hΨ)
  exact ⟨fun x y hxy => h (congrArg e hxy), hΨ⟩

end FurtherProofs.PushForward

end
