/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ConstantClasses
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Pieces carried along a family

Classes of a family with values in `L` which a class `c` into a local object detects are detected
on the open part. If the classes of the open part are the images of a space `H` and those of the
family are read bijectively at a fibre as `H`, they are the same classes; so when the classes of a
piece of `H` on the open part are read in that piece at the fibre, the classes of the family read
in the piece are on the open part images of that piece.

## Main results

* `LanglandsSatake.injective_mapExactFunctor_of_comp_local`: the open part detects the family.
* `LanglandsSatake.exists_mem_of_transport`: a piece is read back on the open part.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian TopologicalSpace DerivedCategory ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

section Local

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- **The open part detects the classes detected by a class into a local object.** -/
theorem injective_mapExactFunctor_of_comp_local (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {J : DerivedCategory (SheafOfModules.{u} S) ⥤ DerivedCategory (SheafOfModules.{u} R)}
    (adj : F.mapDerivedCategory ⊣ J) [IsIso adj.counit] {O L K : SheafOfModules.{u} R} {n q : ℕ}
    (c : Ext L K q) (hK : ∀ C, IsZero (F.mapDerivedCategory.obj C) →
      ∀ f : C ⟶ ((singleFunctor _ 0).obj K)⟦((n + q : ℕ) : ℤ)⟧, f = 0)
    (hc : Function.Injective fun ξ : Ext O L n => ξ.comp c rfl) :
    Function.Injective fun ξ : Ext O L n => ξ.mapExactFunctor F := by
  obtain ⟨r, hr⟩ := exists_unit_app_comp_eq_id F adj hK
  have key : ∀ x : Ext O K (n + q), x.mapExactFunctor F = 0 → x = 0 := fun x hx => by
    have h0 := congrArg (fun y => y.hom) hx
    simp only [Ext.mapExactFunctor_hom, Ext.zero_hom, ShiftedHom.map] at h0
    have h1 : F.mapDerivedCategory.map x.hom = 0 := by
      rw [← cancel_epi ((F.mapDerivedCategorySingleFunctor 0).inv.app O)]
      rw [← cancel_mono ((F.mapDerivedCategory.commShiftIso ((n + q : ℕ) : ℤ)).hom.app _ ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app K)⟦((n + q : ℕ) : ℤ)⟧' )]
      simpa using h0
    refine Ext.ext ?_
    have h2 : x.hom ≫ adj.unit.app _ = 0 := by
      refine (adj.unit.naturality x.hom).trans ?_
      rw [Functor.comp_map, h1, ← F.mapDerivedCategory.map_zero]
      exact (adj.unit.naturality _).symm.trans zero_comp
    rw [Ext.zero_hom, ← Category.comp_id x.hom, ← hr, ← Category.assoc, h2, zero_comp]
  intro ξ ξ' h
  refine hc (sub_eq_zero.1 (key _ ?_))
  refine ((F.mapExtAddHom O K (n + q)).map_sub _ _).trans (sub_eq_zero.2 ?_)
  simp only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp]
  exact congrArg (fun x => x.comp (c.mapExactFunctor F) rfl) h

end Local

/-- **A piece of the open part is read back on the open part**: when the classes of the family
are on the open part images by `G` and read bijectively at a fibre as those of `H`, and those
which are there images of `U` are read in `U`. -/
theorem exists_mem_of_transport {K : Type*} [Field K] {Γ E H E₁ : Type*} [AddCommGroup Γ]
    [Module K Γ] [AddCommGroup E] [Module K E] [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [AddCommGroup E₁] [Module K E₁] (res : Γ →ₗ[K] E)
    (hres : Function.Injective res) (G : H →ₗ[K] E) (hG : ∀ ξ, res ξ ∈ LinearMap.range G)
    (f : Γ →ₗ[K] E₁) (hf : Function.Bijective f) (e : H →ₗ[K] E₁) (he : Function.Bijective e)
    {U : Submodule K H} (hU : ∀ h ∈ U, ∀ ξ, res ξ = G h → f ξ ∈ U.map e) {ξ : Γ}
    (hξ : f ξ ∈ U.map e) : ∃ h ∈ U, res ξ = G h := by
  let ef := (LinearEquiv.ofBijective e he).trans (LinearEquiv.ofBijective f hf).symm
  have : Module.Finite K Γ := Module.Finite.equiv ef
  let r := res.codRestrict (LinearMap.range G) hG
  have hr : Function.Injective r := fun a b h => hres (congrArg Subtype.val h)
  have hG' : Function.Surjective G.rangeRestrict := G.surjective_rangeRestrict
  have hdim : Module.finrank K (LinearMap.range G) ≤ Module.finrank K Γ :=
    (LinearMap.finrank_le_finrank_of_surjective hG').trans ef.finrank_eq.le
  have hbij : Function.Bijective r := ⟨hr, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hr) hdim)).1 hr⟩
  have hGbij : Function.Bijective G.rangeRestrict :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (ef.finrank_eq.trans (LinearEquiv.ofBijective r hbij).finrank_eq)).2 hG', hG'⟩
  let ψ : H →ₗ[K] E₁ := f ∘ₗ (LinearEquiv.ofBijective r hbij).symm.toLinearMap ∘ₗ G.rangeRestrict
  have hψ : Function.Injective ψ :=
    hf.1.comp ((LinearEquiv.ofBijective r hbij).symm.injective.comp hGbij.1)
  have hle : U.map ψ ≤ U.map e := by
    rintro _ ⟨h, hh, rfl⟩
    exact hU h hh _ (congrArg Subtype.val
      ((LinearEquiv.ofBijective r hbij).apply_symm_apply (G.rangeRestrict h)))
  have heq : U.map ψ = U.map e := Submodule.eq_of_le_of_finrank_le hle
    (((U.equivMapOfInjective e he.1).finrank_eq).symm.trans
      (U.equivMapOfInjective ψ hψ).finrank_eq).le
  obtain ⟨h, hh, hψξ⟩ := heq ▸ hξ
  refine ⟨h, hh, ?_⟩
  have h1 : (LinearEquiv.ofBijective r hbij).symm (G.rangeRestrict h) = ξ := hf.1 hψξ
  rw [← h1]
  exact congrArg Subtype.val
    ((LinearEquiv.ofBijective r hbij).apply_symm_apply (G.rangeRestrict h))

end LanglandsSatake

end
