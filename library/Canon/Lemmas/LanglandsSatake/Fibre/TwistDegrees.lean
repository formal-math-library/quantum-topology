/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTransport
import Canon.Lemmas.LanglandsSatake.Fibre.TransportDegrees

/-!
# The twist keeps degrees

Over an injective restriction of pairs the products with the unit show that what dies at the
generic fibre dies at the special one. So if the restrictions commute with the projections to a
degree and the classes of the object at both fibres are of that degree, so is its twisted lift, and
the twist keeps degrees.

## Main results

* `LanglandsSatake.PairTransport.res₀_eq_zero_of_res₁_eq_zero`
* `LanglandsSatake.PairTransport.twist_mem_part`: the twist keeps degrees.
-/

noncomputable section

universe t w

open scoped TensorProduct

namespace LanglandsSatake.PairTransport

variable {K : Type t} [Field K] {HA : Type*} [AddCommGroup HA] [Module K HA]
  {Q₀ : Type*} [AddCommGroup Q₀] [Module K Q₀] {T : FactorTransport.{t, w} K HA Q₀}
  {HU : Type*} [AddCommGroup HU] [Module K HU] {PU : Type*} [AddCommGroup PU] [Module K PU]
  {VU : Type*} [AddCommGroup VU] [Module K VU] {boxU : Q₀ ⊗[K] HU →ₗ[K] PU} {jU : VU →ₗ[K] PU}
  (SU : PairTransport T boxU jU) (one : HU)
  (hcancel : Function.Injective fun q => boxU (q ⊗ₜ one))

include SU hcancel

/-- **What dies at the generic fibre dies at the special one.** -/
theorem res₀_eq_zero_of_res₁_eq_zero {c : T.classes} (h : T.res₁ c = 0) : T.res₀ c = 0 := by
  have h₁ : SU.box (c ⊗ₜ SU.sign.symm one) = 0 := SU.res₁_injective (by
    refine (LinearMap.congr_fun SU.res₁_box (c ⊗ₜ SU.sign.symm one)).trans ?_
    simp [h])
  have h₀ := LinearMap.congr_fun SU.res₀_box (c ⊗ₜ SU.sign.symm one)
  simp only [LinearMap.comp_apply, h₁, map_zero, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h₀
  exact hcancel (h₀.symm.trans (by simp))

/-- **The twist keeps degrees**, read by projections `p₀`, `p₁` and `π` of the classes of the
fibres and of the family. -/
theorem twist_mem_part {ι : Type*} {S : ι → Submodule K HA} (hS : ⨆ i, S i = ⊤)
    {lA : HA →ₗ[K] Q₀} (hlA : Function.Injective lA) {θ : HA ≃ₗ[K] HA} {ξ : HA →ₗ[K] T.classes}
    (hξ₁ : T.res₁ ∘ₗ ξ = T.source) (hξ₀ : T.res₀ ∘ₗ ξ = lA ∘ₗ θ.toLinearMap)
    (p₀ : ι → Q₀ →ₗ[K] Q₀) (p₁ : ι → T.generic →ₗ[K] T.generic)
    (π : ι → T.classes →ₗ[K] T.classes) (hπ₀ : ∀ i c, T.res₀ (π i c) = p₀ i (T.res₀ c))
    (hπ₁ : ∀ i c, T.res₁ (π i c) = p₁ i (T.res₁ c))
    (hind : iSupIndep fun i => LinearMap.eqLocus (p₀ i) LinearMap.id)
    (hl : ∀ i, ∀ x ∈ S i, p₀ i (lA x) = lA x)
    (hsource : ∀ i, ∀ x ∈ S i, p₁ i (T.source x) = T.source x) {i : ι} {x : HA} (hx : x ∈ S i) :
    θ x ∈ S i := by
  refine mem_part_of_map_mem hlA hS hind (fun i u hu => hl i u hu) ?_
  have h₁ : T.res₁ (π i (ξ x) - ξ x) = 0 := by
    have h := LinearMap.congr_fun hξ₁ x
    simp only [LinearMap.comp_apply] at h
    rw [map_sub, hπ₁, h, hsource i x hx, sub_self]
  have h₀ := res₀_eq_zero_of_res₁_eq_zero SU one hcancel h₁
  have h := LinearMap.congr_fun hξ₀ x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [map_sub, hπ₀, h] at h₀
  exact sub_eq_zero.1 h₀

end LanglandsSatake.PairTransport

end
