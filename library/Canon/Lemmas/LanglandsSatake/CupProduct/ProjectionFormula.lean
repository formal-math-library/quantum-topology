/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedUnit
import Canon.Lemmas.LanglandsSatake.CupProduct.ClosedTraces
import Canon.Lemmas.LanglandsSatake.CupProduct.GradedCommutative
import Canon.Lemmas.LanglandsSatake.CupProduct.ShiftedClass
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionClasses
import Canon.Lemmas.LanglandsSatake.Pinning.ChernNaturality

/-!
# The projection formula along a closed immersion

Let `g : X ⟶ Y` be a closed immersion of constant codimension `d` of smooth schemes over an
algebraically closed field of characteristic zero, `c` a class in `Ext (O_Y, O_Y)` and `c'` its
inverse image in `Ext (O_X, O_X)`. Cup product with `c` on `g_* O_X` is the image of `c'`: both have
the same composite with the trace `g_* O_X ⟶ O_Y`, through which the classes of `O_X` inject. So
every class `γ : O_Y ⟶ g_* O_X` satisfies `c · γ = γ · g_* c'`, up to the sign of the degrees.

## Main results

* `LanglandsSatake.exists_traceClass`: the trace.
* `LanglandsSatake.comp_eq_comp_mapExactFunctor_pushforward`: the projection formula.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  DerivedCategory Abelian LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

omit [IsAlgClosed k] [QuasiCompact X.hom] in
/-- The pushforward along a closed immersion is bijective on all classes. -/
theorem bijective_mapExactFunctor_pushforwardDModule
    (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (n : ℕ) :
    Function.Bijective fun y : Ext M N n => y.mapExactFunctor (pushforwardDModule g) := by
  let : HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    HasDerivedCategory.standard _
  have : PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage :=
    ‹PreservesFiniteLimits (pushforwardDModule g)›
  have : PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage :=
    ‹PreservesFiniteColimits (pushforwardDModule g)›
  refine bijective_mapExactFunctor_of_bijective_map (pushforwardDModule g) ?_
  exact RelativeBimodule.bijective_map_embeddingImage g.left.isClosedEmbedding
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
    (isKashiwaraNear_transferBimoduleLeft g) _ _
    ⟨⟨0 - n, have : TStructure.t.IsGE ((singleFunctor _ 0).obj N) 0 := inferInstance
        TStructure.t.isGE_shift _ 0 n (0 - n)⟩,
      ⟨0 - n, have : TStructure.t.IsLE ((singleFunctor _ 0).obj N) 0 := inferInstance
        TStructure.t.isLE_shift _ 0 n (0 - n)⟩⟩

omit [IsAlgClosed k] [QuasiCompact X.hom] [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] [Smooth X.hom] in
/-- The derived inverse image of a module with flat stalks lies in degrees `≥ 0`. -/
theorem isGE_derivedInverseImage_of_flatStalks
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hN : flatStalks Y N) :
    TStructure.t.IsGE ((derivedInverseImage g).obj ((singleFunctor _ 0).obj N)) 0 := by
  have : IsIso ((inverseImageToDegreeZero g).app N) := by
    refine isIso_inverseImageToDegreeZero_app g _ fun x => ?_
    obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Y) (g.left x)
    let := stalkPullbackModule g x
    refine (transferBimodule g).isTorAcyclicAt_of_isInducedRight
      (isInducedRight_transferStalk g hV c hxV) _ ?_
    exact hN (g.left x)
  let e : (derivedInverseImage g).obj ((singleFunctor _ 0).obj N) ≅
      (singleFunctor _ 0).obj ((transferBimodule g).sheafTensorOnSheaves.obj N) :=
    asIso ((inverseImageToDegreeZero g).app N)
  exact TStructure.t.isGE_of_iso e.symm 0

section Traces

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] {d : ℕ}
  (hd : ∀ p, dimensionPairLocus g p ≠ ⊥ → (p.2 : ℤ) = p.1 + d)

include hd in
/-- **The trace of the functions** along a closed immersion `g` of codimension `d`: a class
`g_* O_X ⟶ O_Y` of degree `d` through which the classes of `O_X` inject, and which takes the image
of the inverse image of a class of `O_Y` to that class, up to the sign of the degrees. -/
theorem exists_traceClass :
    ∃ t : Ext ((pushforwardDModule g).obj (structureModule X)) (structureModule Y) d,
      (∀ {a m : ℕ} (h : a + d = m), Function.Injective
        fun b : Ext (structureModule X) (structureModule X) a =>
          (b.mapExactFunctor (pushforwardDModule g)).comp t h) ∧
      ∀ {a m : ℕ} (h : a + d = m) (c : Ext (structureModule Y) (structureModule Y) a)
        (c' : Ext (structureModule X) (structureModule X) a),
        ShiftedHom.map c.hom (derivedInverseImage g) ≫
            (derivedInverseImageStructureModuleIso g).hom⟦(a : ℤ)⟧' =
          (derivedInverseImageStructureModuleIso g).hom ≫ c'.hom →
        (c'.mapExactFunctor (pushforwardDModule g)).comp t h =
          ((-1 : ℤ) ^ (a * d)) • t.comp c ((add_comm d a).trans h) := by
  obtain ⟨δ, hδ, hbij⟩ := exists_traces g hd
  let G := (pushforwardDModule g).mapDerivedCategory
  have h₀ {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hN : flatStalks Y N)
      (φ : ((derivedInverseImage g ⋙ G).obj ((singleFunctor _ 0).obj M))⟦(1 : ℤ)⟧ ⟶
        ((singleFunctor _ 0).obj N)⟦(d : ℤ)⟧) : φ = 0 := by
    have := isGE_derivedInverseImage_of_flatStalks g hN
    have : TStructure.t.IsLE ((derivedInverseImage g).obj ((singleFunctor _ 0).obj M)) 0 :=
      isLE_derivedInverseImage_single g M
    exact eq_zero_of_surjective_map_comp G (δ N) (hbij _ N _).2 φ
  refine ⟨classOfShiftedHom _ (derivedInverseImage g) (derivedInverseImageStructureModuleIso g)
    (δ (structureModule Y)), fun {a m} h => ?_, fun {a m} h c c' hc => ?_⟩
  · exact injective_comp_classOfShiftedHom _ _ _ _ h (hbij _ _ _).1
  · have h₁ := map_hom_comp_shifted (derivedInverseImage g ⋙ G) δ hδ (P := flatStalks Y)
      (fun hS h₂ h₃ => flatStalks_of_shortExact hS h₂ h₃) exists_epi_flatStalks h₀
      flatStalks_structureModule c (m := m) (by omega)
    rw [ShiftedHom.comp_map] at h₁
    refine (mapExactFunctor_comp_classOfShiftedHom _ _ _ _ h hc h₁).trans (congrArg (· • _) ?_)
    rw [← Nat.cast_mul, Int.coe_negOnePow_natCast]

include hd in
/-- **The projection formula** along a closed immersion `g` of constant codimension: cup products
with a class of `O_Y` pass classes `O_Y ⟶ g_* O_X` and become the images of cup products with its
inverse image, up to the sign of the degrees. -/
theorem comp_eq_comp_mapExactFunctor_pushforward {a n m : ℕ}
    {c : Ext (structureModule Y) (structureModule Y) a}
    {c' : Ext (structureModule X) (structureModule X) a}
    (hc : ShiftedHom.map c.hom (derivedInverseImage g) ≫
        (derivedInverseImageStructureModuleIso g).hom⟦(a : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso g).hom ≫ c'.hom)
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) n)
    (h : a + n = m) :
    c.comp γ h = ((-1 : ℤ) ^ (a * n)) •
      γ.comp (c'.mapExactFunctor (pushforwardDModule g)) ((add_comm n a).trans h) := by
  obtain ⟨t, ht, htc⟩ := exists_traceClass g hd
  obtain ⟨τ, rfl, hτ⟩ := exists_natural_classes_structureModule c
  obtain ⟨u, hu⟩ := (bijective_mapExactFunctor_pushforwardDModule g _ _ a).2
    (τ ((pushforwardDModule g).obj (structureModule X)))
  have huc : u = c' := ht rfl (by
    change (u.mapExactFunctor _).comp t _ = (c'.mapExactFunctor _).comp t _
    rw [htc rfl _ c' hc, hτ t (add_comm d a), smul_smul, ← pow_add, (Even.add_self _).neg_one_pow,
      one_smul]
    exact congrArg (fun z => Ext.comp z t rfl) hu)
  subst huc
  refine Eq.trans ?_ (congrArg (fun z => ((-1 : ℤ) ^ (a * n)) • Ext.comp γ z _) hu.symm)
  rw [hτ γ, smul_smul, ← pow_add, (Even.add_self _).neg_one_pow, one_smul]

end Traces

end LanglandsSatake

end
