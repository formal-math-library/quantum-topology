/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairTransport

/-!
# The twist and the restriction that the exchange reads

The transport of an object with the unit gives an automorphism `θ` of its classes, the comparison
of the generic fibre with the lift at the special one. For every pair over it the classes of the
family are then read at the generic fibre by an isomorphism `R` to the tensor product, and at
the special fibre they are the products of the lifts twisted by `θ`.

## Main results

* `LanglandsSatake.PairTransport.exists_twist`: the twist.
* `LanglandsSatake.PairTransport.exists_restriction`: the two readings of the family.
-/

noncomputable section

universe t w

open scoped TensorProduct

namespace LanglandsSatake

namespace PairTransport

variable {K : Type t} [Field K] {HA : Type*} [AddCommGroup HA] [Module K HA] [FiniteDimensional K HA]
  {Q₀ : Type*} [AddCommGroup Q₀] [Module K Q₀] {T : FactorTransport.{t, w} K HA Q₀}

/-- **The twist**: classes of the family lift `source`, and at the special fibre they are the
lifts `lA` after an automorphism. -/
theorem exists_twist {HU : Type*} [AddCommGroup HU] [Module K HU] [FiniteDimensional K HU]
    {PU : Type*} [AddCommGroup PU] [Module K PU] {VU : Type*} [AddCommGroup VU] [Module K VU]
    [FiniteDimensional K VU] {boxU : Q₀ ⊗[K] HU →ₗ[K] PU} {jU : VU →ₗ[K] PU}
    (SU : PairTransport T boxU jU) (one : HU) (hone : Function.Bijective fun r : K => r • one)
    (ρ : VU ≃ₗ[K] HA) (lA : HA →ₗ[K] Q₀) (hlift : ∀ x, jU (ρ.symm x) = boxU (lA x ⊗ₜ one))
    (hcancel : Function.Injective fun q => boxU (q ⊗ₜ one)) :
    Function.Injective lA ∧ ∃ (θ : HA ≃ₗ[K] HA) (ξ : HA →ₗ[K] T.classes),
      T.res₁ ∘ₗ ξ = T.source ∧ T.res₀ ∘ₗ ξ = lA ∘ₗ θ.toLinearMap := by
  let ι : K ≃ₗ[K] HU := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K HU one) hone
  let τ : HA ≃ₗ[K] HA ⊗[K] HU := (TensorProduct.rid K HA).symm ≪≫ₗ ι.lTensor HA
  have hτ : ∀ x, τ x = x ⊗ₜ one := fun x => by
    simp [τ, show ι 1 = one from one_smul K one]
  let iS := SU.box ∘ₗ (TensorProduct.mk K T.classes HU).flip (SU.sign.symm one)
  let i₀ := boxU ∘ₗ (TensorProduct.mk K Q₀ HU).flip one
  let i₁ := SU.box₁ ∘ₗ (TensorProduct.mk K T.generic HU).flip one
  have hR₀ : SU.res₀ ∘ₗ iS = i₀ ∘ₗ T.res₀ := LinearMap.ext fun x => by
    refine (LinearMap.congr_fun SU.res₀_box (x ⊗ₜ SU.sign.symm one)).trans ?_
    simp [i₀]
  have hR₁ : SU.res₁ ∘ₗ iS = i₁ ∘ₗ T.res₁ := LinearMap.ext fun x => by
    refine (LinearMap.congr_fun SU.res₁_box (x ⊗ₜ SU.sign.symm one)).trans ?_
    simp [i₁]
  obtain ⟨hU, hUimage⟩ := SU.conditions
  have hj₁ : SU.box₁ ∘ₗ T.source.rTensor HU ∘ₗ τ.toLinearMap =
      i₁ ∘ₗ T.source ∘ₗ (LinearEquiv.refl K HA).toLinearMap := LinearMap.ext fun x => by
    simp [i₁, hτ]
  rw [← LinearMap.range_comp_of_range_eq_top (SU.box₁ ∘ₗ T.source.rTensor HU) τ.range,
    LinearMap.comp_assoc, hj₁] at hUimage
  obtain ⟨hlA, ξ, hξ₁, hξ₀⟩ := lift_conditions_of_unit iS i₀ i₁ hcancel SU.res₁_injective
    T.res₁_surjective hR₀ hR₁ ρ (LinearEquiv.refl K HA) (lA := lA)
    (LinearMap.ext fun v => by simpa [i₀] using hlift (ρ v)) rfl hU hUimage
  let e := LinearEquiv.ofInjective lA hlA
  let g : HA →ₗ[K] HA := e.symm.toLinearMap ∘ₗ (T.res₀ ∘ₗ ξ).codRestrict lA.range
    fun x => hξ₀ ▸ LinearMap.mem_range_self _ x
  have hg : lA ∘ₗ g = T.res₀ ∘ₗ ξ := LinearMap.ext fun x => by
    change lA (e.symm _) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨y, hy⟩ : lA x ∈ (T.res₀ ∘ₗ ξ).range := hξ₀.symm ▸ LinearMap.mem_range_self lA x
    exact ⟨y, hlA ((LinearMap.congr_fun hg y).trans hy)⟩
  exact ⟨hlA, LinearEquiv.ofBijective g ⟨g.injective_iff_surjective.2 hsurj, hsurj⟩, ξ, hξ₁, hg.symm⟩

variable {HB : Type*} [AddCommGroup HB] [Module K HB] [FiniteDimensional K HB]
  {P₀ : Type*} [AddCommGroup P₀] [Module K P₀] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {box₀ : Q₀ ⊗[K] HB →ₗ[K] P₀} {j₀ : V →ₗ[K] P₀}

/-- **The two readings of the family.** -/
theorem exists_restriction (S : PairTransport T box₀ j₀) {lA : HA →ₗ[K] Q₀} {θ : HA ≃ₗ[K] HA}
    {ξ : HA →ₗ[K] T.classes} (hξ₁ : T.res₁ ∘ₗ ξ = T.source)
    (hξ₀ : T.res₀ ∘ₗ ξ = lA ∘ₗ θ.toLinearMap) :
    ∃ R : V ≃ₗ[K] HA ⊗[K] HB, ∀ v,
      S.res₁ (S.family v) = S.box₁ (T.source.rTensor HB (R v)) ∧
      S.res₀ (S.family v) = box₀ (lA.rTensor HB (θ.toLinearMap.rTensor HB (R v))) := by
  let F := S.box ∘ₗ TensorProduct.map ξ S.sign.symm.toLinearMap
  have hF₁ : S.res₁ ∘ₗ F = S.box₁ ∘ₗ T.source.rTensor HB := TensorProduct.ext' fun x y => by
    refine (LinearMap.congr_fun S.res₁_box _).trans ?_
    simp [← hξ₁]
  obtain ⟨L, hL⟩ : ∃ L : V →ₗ[K] HA ⊗[K] HB, ∀ v, F (L v) = S.family v := by
    have hle : S.family.range ≤ F.range := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨t, ht⟩ := S.family_mem₁ v
      exact ⟨t, S.res₁_injective ((LinearMap.congr_fun hF₁ t).trans ht)⟩
    obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
    refine ⟨s ∘ₗ S.family.codRestrict F.range fun v => hle (LinearMap.mem_range_self _ v),
      fun v => ?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hs
      ⟨S.family v, hle (LinearMap.mem_range_self _ v)⟩)
  have hLinj : Function.Injective L := fun v v' h =>
    S.family_injective ((hL v).symm.trans ((congrArg F h).trans (hL v')))
  have hdim : Module.finrank K V = Module.finrank K (HA ⊗[K] HB) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hLinj) S.finrank_le
  refine ⟨LinearEquiv.ofBijective L ⟨hLinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hLinj⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [← hL]
    exact LinearMap.congr_fun hF₁ _
  · rw [← hL]
    refine (LinearMap.congr_fun S.res₀_box _).trans (congrArg box₀ ?_)
    change _ = lA.rTensor HB (θ.toLinearMap.rTensor HB (L v))
    generalize L v = t
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y => simpa using congrArg (· ⊗ₜ[K] y) (LinearMap.congr_fun hξ₀ x)

end PairTransport

end LanglandsSatake

end
