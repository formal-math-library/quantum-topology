import Canon.Published2.ExactTriangle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isomorphisms of exact triangles

Two exact triangles of finite-dimensional vector spaces are isomorphic when the dimensions agree.

## Main results

* `Published2.IsExactTriangle.exists_equiv`: the isomorphism.
-/

open Function LinearMap Module

namespace Published2

variable {K : Type*} [Field K] {V₁ V₂ V₃ W₁ W₂ W₃ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
  [AddCommGroup V₃] [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W₃] [Module K V₁]
  [Module K V₂] [Module K V₃] [Module K W₁] [Module K W₂] [Module K W₃]

/-- The middle space of an exact pair of maps is the product of complements of the two kernels. -/
theorem exists_prodEquiv {α : V₁ →ₗ[K] V₂} {β : V₂ →ₗ[K] V₃} (h : Exact α β) {A : Submodule K V₁}
    {B : Submodule K V₂} (hA : IsCompl A (ker α)) (hB : IsCompl B (ker β)) :
    ∃ e : (A × B) ≃ₗ[K] V₂, ∀ x, e x = α x.1 + x.2 := by
  refine ⟨.ofBijective ((α ∘ₗ A.subtype).coprod B.subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun v => ?_⟩, fun x => rfl⟩
  · replace hx : α x.1 + x.2 = 0 := hx
    have h1 : β x.2 = 0 := by
      have h2 := congrArg β hx
      rwa [map_add, h.apply_apply_eq_zero, zero_add, map_zero] at h2
    have h2 : x.2 = 0 := Subtype.ext ((Submodule.disjoint_def.1 hB.disjoint) _ x.2.2 h1)
    rw [h2, ZeroMemClass.coe_zero, add_zero] at hx
    exact Prod.ext (Subtype.ext ((Submodule.disjoint_def.1 hA.disjoint) _ x.1.2 hx)) h2
  · obtain ⟨b, c, hb, hc, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hB.codisjoint v
    obtain ⟨u, rfl⟩ := (h c).1 hc
    obtain ⟨a, d, ha, hd, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hA.codisjoint u
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by simp [mem_ker.1 hd, add_comm]⟩

variable [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
  [FiniteDimensional K W₁] [FiniteDimensional K W₂] [FiniteDimensional K W₃]

/-- **Exact triangles with the same dimensions are isomorphic.** -/
theorem IsExactTriangle.exists_equiv {α : V₁ →ₗ[K] V₂} {β : V₂ →ₗ[K] V₃} {γ : V₃ →ₗ[K] V₁}
    {α' : W₁ →ₗ[K] W₂} {β' : W₂ →ₗ[K] W₃} {γ' : W₃ →ₗ[K] W₁} (h : IsExactTriangle α β γ)
    (h' : IsExactTriangle α' β' γ') (h₁ : finrank K V₁ = finrank K W₁)
    (h₂ : finrank K V₂ = finrank K W₂) (h₃ : finrank K V₃ = finrank K W₃) :
    ∃ (e₁ : V₁ ≃ₗ[K] W₁) (e₂ : V₂ ≃ₗ[K] W₂) (e₃ : V₃ ≃ₗ[K] W₃), (∀ v, e₂ (α v) = α' (e₁ v)) ∧
      (∀ v, e₃ (β v) = β' (e₂ v)) ∧ ∀ v, e₁ (γ v) = γ' (e₃ v) := by
  obtain ⟨A, hA⟩ := (ker α).exists_isCompl
  obtain ⟨B, hB⟩ := (ker β).exists_isCompl
  obtain ⟨C, hC⟩ := (ker γ).exists_isCompl
  obtain ⟨A', hA'⟩ := (ker α').exists_isCompl
  obtain ⟨B', hB'⟩ := (ker β').exists_isCompl
  obtain ⟨C', hC'⟩ := (ker γ').exists_isCompl
  obtain ⟨u₁, hu₁⟩ := exists_prodEquiv h.exact_right hC.symm hA.symm
  obtain ⟨u₂, hu₂⟩ := exists_prodEquiv h.exact_left hA.symm hB.symm
  obtain ⟨u₃, hu₃⟩ := exists_prodEquiv h.exact_middle hB.symm hC.symm
  obtain ⟨w₁, hw₁⟩ := exists_prodEquiv h'.exact_right hC'.symm hA'.symm
  obtain ⟨w₂, hw₂⟩ := exists_prodEquiv h'.exact_left hA'.symm hB'.symm
  obtain ⟨w₃, hw₃⟩ := exists_prodEquiv h'.exact_middle hB'.symm hC'.symm
  have d₁ := u₁.finrank_eq
  have d₂ := u₂.finrank_eq
  have d₃ := u₃.finrank_eq
  have d₁' := w₁.finrank_eq
  have d₂' := w₂.finrank_eq
  have d₃' := w₃.finrank_eq
  rw [finrank_prod] at d₁ d₂ d₃ d₁' d₂' d₃'
  have a : A ≃ₗ[K] A' := .ofFinrankEq _ _ (by omega)
  have b : B ≃ₗ[K] B' := .ofFinrankEq _ _ (by omega)
  have c : C ≃ₗ[K] C' := .ofFinrankEq _ _ (by omega)
  refine ⟨u₁.symm ≪≫ₗ (c.prodCongr a) ≪≫ₗ w₁, u₂.symm ≪≫ₗ (a.prodCongr b) ≪≫ₗ w₂,
    u₃.symm ≪≫ₗ (b.prodCongr c) ≪≫ₗ w₃, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := u₁.surjective v
    have e : α (u₁ x) = u₂ (x.2, 0) := by simp [hu₁, hu₂, h.exact_right.apply_apply_eq_zero]
    rw [e]
    simp [hw₁, hw₂, h'.exact_right.apply_apply_eq_zero]
  · obtain ⟨x, rfl⟩ := u₂.surjective v
    have e : β (u₂ x) = u₃ (x.2, 0) := by simp [hu₂, hu₃, h.exact_left.apply_apply_eq_zero]
    rw [e]
    simp [hw₂, hw₃, h'.exact_left.apply_apply_eq_zero]
  · obtain ⟨x, rfl⟩ := u₃.surjective v
    have e : γ (u₃ x) = u₁ (x.2, 0) := by simp [hu₃, hu₁, h.exact_middle.apply_apply_eq_zero]
    rw [e]
    simp [hw₃, hw₁, h'.exact_middle.apply_apply_eq_zero]

end Published2
