import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines

/-!
# The second factor of a map of products of lines

A map between tensor products of invertible modules is, over a given spanning map of the first
factors, the product with exactly one map of the second factors.

## Main results

* `LanglandsTheory.Hecke.existsUnique_right_factor`
* `LanglandsTheory.Hecke.tmul_left_cancel`
-/

noncomputable section

universe u

open LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {R S : Type u} [CommRing R] [CommRing S] {N₁ N₂ : Type u} [AddCommGroup N₁] [Module S N₁]
  [AddCommGroup N₂] [Module S N₂] [Module.Invertible S N₁]

/-- A linear map from an invertible module into its product with another is the product with one
element. -/
theorem existsUnique_tmul_eq (ℓ : N₁ →ₗ[S] N₁ ⊗[S] N₂) : ∃! y, ∀ x, x ⊗ₜ[S] y = ℓ x := by
  let e : N₁ ⊗[S] Module.Dual S N₁ ≃ₗ[S] S :=
    TensorProduct.comm S N₁ (Module.Dual S N₁) ≪≫ₗ Module.Invertible.linearEquiv S N₁
  let E := Module.Invertible.rTensorEquiv S N₂ e
  let ℓ' : S ⊗[S] N₁ →ₗ[S] N₂ ⊗[S] N₁ :=
    (TensorProduct.comm S N₁ N₂).toLinearMap ∘ₗ ℓ ∘ₗ (TensorProduct.lid S N₁).toLinearMap
  have key : ∀ y : N₂, (∀ x, x ⊗ₜ[S] y = ℓ x) ↔ E (LinearMap.toSpanSingleton S N₂ y) = ℓ' := by
    intro y
    refine ⟨fun h => TensorProduct.ext' fun s x => ?_, fun h x => ?_⟩
    · change (LinearMap.toSpanSingleton S N₂ y s) ⊗ₜ[S] x = _
      simp [ℓ', ← h, TensorProduct.smul_tmul']
    · apply (TensorProduct.comm S N₁ N₂).injective
      have h' := LinearMap.congr_fun h ((1 : S) ⊗ₜ x)
      change LinearMap.toSpanSingleton S N₂ y 1 ⊗ₜ[S] x = _ at h'
      simpa [ℓ'] using h'
  obtain ⟨f, hf⟩ := E.surjective ℓ'
  obtain ⟨y, rfl⟩ : ∃ y, f = LinearMap.toSpanSingleton S N₂ y :=
    ⟨f 1, LinearMap.ext_ring (by simp)⟩
  refine ⟨y, (key y).2 hf, fun z hz => ?_⟩
  simpa using LinearMap.congr_fun (E.injective (((key z).1 hz).trans hf.symm)) 1

variable {σ : R →+* S} {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂]

/-- Elements with equal products with a spanning image agree. -/
theorem tmul_left_cancel {r₁ : M₁ →ₛₗ[σ] N₁} (hr₁ : Submodule.span S (Set.range r₁) = ⊤)
    {y y' : N₂} (h : ∀ a, r₁ a ⊗ₜ[S] y = r₁ a ⊗ₜ[S] y') : y = y' := by
  refine (existsUnique_tmul_eq ((TensorProduct.mk S N₁ N₂).flip y')).unique (fun x => ?_)
    fun _ => rfl
  have e : (TensorProduct.mk S N₁ N₂).flip y = (TensorProduct.mk S N₁ N₂).flip y' :=
    LinearMap.ext_on hr₁ (Set.forall_mem_range.2 h)
  exact LinearMap.congr_fun e x

/-- **A map of products has one second factor** over a spanning map of the first factors. -/
theorem existsUnique_right_factor [Module.Invertible R M₁] {r₁ : M₁ →ₛₗ[σ] N₁}
    (hr₁ : Submodule.span S (Set.range r₁) = ⊤) (ψ : M₁ ⊗[R] M₂ →ₛₗ[σ] N₁ ⊗[S] N₂) :
    ∃! r₂ : M₂ →ₛₗ[σ] N₂, ∀ a b, ψ (a ⊗ₜ b) = r₁ a ⊗ₜ r₂ b := by
  choose ℓ hℓ _ using fun b => existsUnique_semilinear_extension (τ := RingHom.id S) (ν := σ)
    hr₁ (fun _ => rfl) (ψ.comp ((TensorProduct.mk R M₁ M₂).flip b))
  choose y hy _ using fun b => existsUnique_tmul_eq (ℓ b)
  have hψ : ∀ a b, ψ (a ⊗ₜ b) = r₁ a ⊗ₜ y b := fun a b => ((hy b (r₁ a)).trans (hℓ b a)).symm
  refine ⟨{ toFun := y, map_add' := fun b b' => ?_, map_smul' := fun c b => ?_ }, hψ,
    fun r hr => LinearMap.ext fun b => tmul_left_cancel hr₁ fun a => ?_⟩
  · refine tmul_left_cancel hr₁ fun a => ?_
    rw [← hψ, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, hψ, hψ]
  · refine tmul_left_cancel hr₁ fun a => ?_
    rw [← hψ, TensorProduct.tmul_smul, map_smulₛₗ, TensorProduct.tmul_smul, hψ]
  · exact (hr a b).symm.trans (hψ a b)

end LanglandsTheory.Hecke
