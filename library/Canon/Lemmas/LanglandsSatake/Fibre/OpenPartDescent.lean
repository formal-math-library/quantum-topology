/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.FibreClass
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedProducts

/-!
# Supports read on an open part

Let an exact functor `F` on sheaves of modules, as restriction to an open part, have a derived
right adjoint with invertible counit and see the stalks over an open `U`. A map into a complex `B`
which receives nothing from the complexes killed by `F` is supported outside `U` as soon as its
image is supported outside what lies over `U`. A class which differs from the Gysin image of a
supported class by one that a class `c` kills has, followed by `c`, that support.

## Main results

* `LanglandsSatake.factorsOutside_of_map`
* `LanglandsSatake.factorsOutside_of_restrictModules`
* `LanglandsSatake.factorsOutside_comp_of_sub_gysinClass`
-/

noncomputable section

universe w w' w₁ w₂ u

open CategoryTheory Limits Abelian TopologicalSpace Opposite Pretriangulated ClassicalLanglands
  LanglandsStatement DerivedCategory

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Descent

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
  {U : Opens X} [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing U R))]
  {U' : Opens Y} [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing U' S))]

omit [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing U R))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing U' S))] in
/-- An object receiving nothing from the complexes killed by `F` is a retract of the image of its
restriction. -/
theorem exists_unit_app_comp_eq_id (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {J : DerivedCategory (SheafOfModules.{u} S) ⥤ DerivedCategory (SheafOfModules.{u} R)}
    (adj : F.mapDerivedCategory ⊣ J) [IsIso adj.counit] {B : DerivedCategory (SheafOfModules.{u} R)}
    (hB : ∀ C, IsZero (F.mapDerivedCategory.obj C) → ∀ f : C ⟶ B, f = 0) :
    ∃ r : J.obj (F.mapDerivedCategory.obj B) ⟶ B, adj.unit.app B ≫ r = 𝟙 B := by
  obtain ⟨Z, p, q, hT⟩ := distinguished_cocone_triangle (adj.unit.app B)
  have hZ : IsZero (F.mapDerivedCategory.obj Z) := Adjunction.isZero_map_cone_unit adj hT
  let T := (Triangle.mk (adj.unit.app B) p q).invRotate
  have h₁ : T.mor₁ = 0 := hB _ (IsZero.of_iso ((shiftFunctor _ (-1 : ℤ)).map_isZero hZ)
    ((F.mapDerivedCategory.commShiftIso (-1 : ℤ)).app Z)) _
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ T (inv_rot_of_distTriang _ hT) (𝟙 B)
    (h₁.symm ▸ zero_comp)
  exact ⟨r, hr.symm⟩

/-- **Supports descend along a restriction**: a map into an object receiving nothing from the
complexes killed by `F` is supported outside `U` if its image is supported outside `U'`. -/
theorem factorsOutside_of_map (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {J : DerivedCategory (SheafOfModules.{u} S) ⥤ DerivedCategory (SheafOfModules.{u} R)}
    (adj : F.mapDerivedCategory ⊣ J) [IsIso adj.counit]
    (hF : ∀ M, (∀ y ∈ U', IsZero ((SheafOfModules.stalkAb S y).obj (F.obj M))) →
      ∀ x ∈ U, IsZero ((SheafOfModules.stalkAb R x).obj M))
    {A B : DerivedCategory (SheafOfModules.{u} R)}
    (hB : ∀ C, IsZero (F.mapDerivedCategory.obj C) → ∀ f : C ⟶ B, f = 0) {a : A ⟶ B}
    (ha : FactorsOutside U' (F.mapDerivedCategory.map a)) : FactorsOutside U a := by
  obtain ⟨N, u, v, hN, huv⟩ := ha
  obtain ⟨r', hr'⟩ := exists_unit_app_comp_eq_id F adj hB
  refine ⟨J.obj N, adj.unit.app A ≫ J.map u, J.map v ≫ r',
    supportOutside_of_isZero_stalkAb_homology fun i x hx => ?_, ?_⟩
  · refine hF _ (fun y hy => ?_) x hx
    refine IsZero.of_iso (isZero_stalkAb_homology_of_mem hN i hy)
      ((SheafOfModules.stalkAb S y).mapIso (((F.mapDerivedHomologyIso i).app (J.obj N)).symm ≪≫
        (homologyFunctor _ i).mapIso (asIso (adj.counit.app N))))
  · rw [Category.assoc, ← J.map_comp_assoc, huv]
    exact (adj.unit.naturality_assoc a r').symm.trans
      ((congrArg (a ≫ ·) hr').trans (Category.comp_id a))

variable {D : Opens X} [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
  {U₀ : Opens ((Opens.toTopCat X).obj D)}
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing U₀ (restrictSheafRing D R)))]

/-- Supports descend from an open `D`, for an object receiving nothing from the complexes
vanishing on `D`. -/
theorem factorsOutside_of_restrictModules (hU : U ≤ D) (hU₀ : ∀ y : D, y.1 ∈ U → y ∈ U₀)
    {A B : DerivedCategory (SheafOfModules.{u} R)}
    (hB : ∀ C, supportOutside D R C → ∀ f : C ⟶ B, f = 0) {a : A ⟶ B}
    (ha : FactorsOutside U₀ ((restrictModules D R).mapDerivedCategory.map a)) :
    FactorsOutside U a := by
  obtain ⟨J, adj, hc, -⟩ := exists_derived_restrictModules_adjunction D R
  refine factorsOutside_of_map (restrictModules D R) adj (fun M hM x hx => ?_) hB ha
  have := AddCommGrpCat.subsingleton_of_isZero (hM ⟨x, hU hx⟩ (hU₀ ⟨x, hU hx⟩ hx))
  have := (SixOperations.SheafRightQuotient.bijective_restrictStalkHom D M
    ⟨x, hU hx⟩).2.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end Descent

section Gysin

attribute [local instance] HasDerivedCategory.standard

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {V : Opens X} {U : Opens Y}
  (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- **A class differing from the Gysin image of a supported one by a class that `c` kills is,
followed by `c`, supported where that image is.** -/
theorem factorsOutside_comp_of_sub_gysinClass
    (hG : ∀ M, (∀ x ∈ V, IsZero ((SheafOfModules.stalkAb R x).obj M)) →
      ∀ y ∈ U, IsZero ((SheafOfModules.stalkAb S y).obj (G.obj M)))
    {O : SheafOfModules.{u} S} {O₀ M : SheafOfModules.{u} R} {d m n q r : ℕ}
    (γ : Ext O (G.obj O₀) d) (h : d + m = n) {a : Ext O₀ M m} (ha : FactorsOutside V a.hom)
    (x : Ext O (G.obj M) n) {K : SheafOfModules.{u} S} (c : Ext (G.obj M) K q) (hr : n + q = r)
    (hx : (x - gysinClass G γ h a).comp c hr = 0) :
    FactorsOutside U (x.comp c hr).hom := by
  have hx' : x.comp c hr = (gysinClass G γ h a).comp c hr := by
    rw [← sub_eq_zero, ← hx]
    simp [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp]
  have hGa := factorsOutside_mapExactFunctor (V := U) G hG ha
  rw [hx', gysinClass, Ext.comp_hom, Ext.comp_hom, ShiftedHom.comp, ShiftedHom.comp]
  exact ((((hGa.shift (d : ℤ)).comp _).precomp _).comp _)

end Gysin

end LanglandsSatake

end
