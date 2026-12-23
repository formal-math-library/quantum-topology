/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique

/-!
# A fundamental class on the endomorphisms of the functions

A fundamental class followed by the direct image of an endomorphism of the functions runs
bijectively over all the classes of its degree: the endomorphisms and the classes are both given
by their parts.

## Main results

* `LanglandsSatake.bijective_comp_map_of_isFundamentalClass`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] (g : X ⟶ Y)
  [IsClosedImmersion g.left] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {c : ℕ}
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c))
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}

omit [IsClosedImmersion g.left] [QuasiCompact X.hom] [QuasiCompact Y.hom] in
/-- An endomorphism of the functions that a fundamental class kills is zero on the functions
supported in each dimension. -/
theorem sectionsSupportedInι_comp_eq_zero_of_isFundamentalClass (hγ : IsFundamentalClass γ)
    {a : structureModule X ⟶ structureModule X}
    (h0 : γ.comp (Ext.mk₀ ((pushforwardDModule g).map a)) (add_zero c) = 0) (n : ℕ) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫ a = 0 := by
  obtain ⟨η, hη⟩ := exists_natTrans_app_structureModule (dimensionProjection X n)
  have hcom : dimensionProjection X n ≫ a = a ≫ dimensionProjection X n := by
    rw [← hη]
    exact (η.naturality a).symm
  refine (Ext.mk₀_bijective _ _).1 ((bijective_parts_of_isFundamentalClass g hγ n
    (structureModule X) (add_zero c)).1 ?_)
  rw [Ext.mk₀_zero]
  dsimp only
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero, Ext.comp_zero, gysinClassPart,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← Functor.map_comp, ← Category.assoc, structureModuleRetraction_sectionsSupportedInι,
    hcom, Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero γ, h0,
    Ext.zero_comp, Ext.comp_zero]

omit [IsClosedImmersion g.left] [QuasiCompact Y.hom] in
/-- A fundamental class kills no endomorphism of the functions. -/
theorem injective_comp_map_of_isFundamentalClass (hγ : IsFundamentalClass γ) :
    Function.Injective fun f : structureModule X ⟶ structureModule X =>
      γ.comp (Ext.mk₀ ((pushforwardDModule g).map f)) (add_zero c) := by
  classical
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  intro f f' hff
  rw [← sub_eq_zero]
  have h0 : γ.comp (Ext.mk₀ ((pushforwardDModule g).map (f - f'))) (add_zero c) = 0 := by
    rw [Functor.map_sub, sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg, Ext.comp_add, Ext.comp_neg,
      ← sub_eq_add_neg, sub_eq_zero]
    exact hff
  have hn := sectionsSupportedInι_comp_eq_zero_of_isFundamentalClass g hγ h0
  calc f - f' = (∑ n ∈ s, dimensionProjection X n) ≫ (f - f') := by
        rw [sum_dimensionProjection X hs, Category.id_comp]
    _ = 0 := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [← structureModuleRetraction_sectionsSupportedInι, Category.assoc, hn n, comp_zero]

include hc in
/-- The classes in the degree of a fundamental class come from the endomorphisms. -/
theorem surjective_comp_map_of_isFundamentalClass (hγ : IsFundamentalClass γ) :
    Function.Surjective fun f : structureModule X ⟶ structureModule X =>
      γ.comp (Ext.mk₀ ((pushforwardDModule g).map f)) (add_zero c) := by
  classical
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  intro y
  change Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c at y
  have hex : ∀ n, ∃ a : structureModuleOfDim X n ⟶ structureModuleOfDim X n,
      gysinClassPart y (n + c) n = (gysinClassPart γ (n + c) n).comp
        (Ext.mk₀ ((pushforwardDModule g).map a)) (add_zero c) := fun n => by
    obtain ⟨b, hb⟩ := (bijective_parts_of_isFundamentalClass g hγ n _ (add_zero c)).2
      (gysinClassPart y (n + c) n)
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    exact ⟨a, hb.symm.trans (congrArg (fun z => Ext.comp _ z _) (Ext.mapExactFunctor_mk₀ _ _))⟩
  choose a ha using hex
  let f := ∑ n ∈ s, structureModuleRetraction X n ≫ a n ≫
    sectionsSupportedInι (structureModule X) (dimensionLocus X n)
  refine ⟨f, ext_gysinClassPart g hc fun n => ?_⟩
  have hf : f ≫ structureModuleRetraction X n = structureModuleRetraction X n ≫ a n := by
    simp only [f, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single n (fun m _ hm => by
      simp [sectionsSupportedInι_retraction_of_ne hm]) fun h => ?_]
    · simp [sectionsSupportedInι_retraction_self]
    · exact (isZero_sectionsSupportedIn (structureModule X) (hs n h)).eq_of_tgt _ _
  rw [ha n, gysinClassPart, gysinClassPart,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, ← Functor.map_comp,
    hf]

include hc in
/-- **A fundamental class followed by endomorphisms of the functions is bijective.** -/
theorem bijective_comp_map_of_isFundamentalClass (hγ : IsFundamentalClass γ) :
    Function.Bijective fun f : structureModule X ⟶ structureModule X =>
      γ.comp (Ext.mk₀ ((pushforwardDModule g).map f)) (add_zero c) :=
  ⟨injective_comp_map_of_isFundamentalClass g hγ,
    surjective_comp_map_of_isFundamentalClass g hc hγ⟩

end LanglandsSatake

end
