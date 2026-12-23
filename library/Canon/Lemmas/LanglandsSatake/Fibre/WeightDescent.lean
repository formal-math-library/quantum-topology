/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleCover
import Canon.Lemmas.LanglandsSatake.Fibre.OpenPartDescent
import Canon.Lemmas.LanglandsSatake.Fibre.WeightSpecialisation
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# The support of a class on an open determining the module

A class into a module that is determined on an open `D` has its support read on an open subscheme
with image `D`, as a product with the class of a function has where the function is invertible.
So if a class is there the Gysin image of a supported class, its products into such modules have
that support.

## Main results

* `LanglandsSatake.factorsOutside_of_restrict_local`
* `LanglandsSatake.factorsOutside_comp_of_gysinClass_local`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {V X : Over (Spec (CommRingCat.of k))} (j : V ⟶ X)
  [IsOpenImmersion j.left]

omit [CharZero k] in
/-- Restriction along an open immersion sees the stalks. -/
theorem isZero_stalkAb_of_restrictDModules {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {y : V.left}
    (h : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf V) y).obj
      ((restrictDModules j).obj M))) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) (j.left y)).obj M) := by
  have := AddCommGrpCat.subsingleton_of_isZero h
  have : Subsingleton ↑(TopCat.Presheaf.stalk M.val.presheaf (j.left y)) :=
    subsingleton_of_forall_eq 0 fun t => by
      obtain ⟨W, hW, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf t
      let W' := j.left ⁻¹ᵁ W
      let N : TopCat.Presheaf AddCommGrpCat.{u} V.left := ((restrictDModules j).obj M).val.presheaf
      have : Subsingleton ↑(TopCat.Presheaf.stalk N y) :=
        AddCommGrpCat.subsingleton_of_isZero h
      let m' : ((restrictDModules j).obj M).val.obj (op W') :=
        M.val.presheaf.map (homOfLE (j.left.image_preimage_le W)).op m
      have hm : N.germ W' y hW m' = N.germ W' y hW 0 := Subsingleton.elim _ _
      obtain ⟨W'', hy, i, i', he⟩ := TopCat.Presheaf.germ_eq N y hW hW _ _ hm
      have h0 : M.val.presheaf.map
          (homOfLE ((j.left.image_mono i.le).trans (j.left.image_preimage_le W))).op m = 0 :=
        ((ConcreteCategory.congr_hom (M.val.presheaf.map_comp
          (homOfLE (j.left.image_preimage_le W)).op (homOfLE (j.left.image_mono i.le)).op) m).trans
            he).trans (map_zero _)
      rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf
        (homOfLE ((j.left.image_mono i.le).trans (j.left.image_preimage_le W))) (j.left y)
        ⟨y, hy, rfl⟩ m, h0, map_zero]
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

omit [CharZero k] in
/-- Complexes killed by restriction to an open subscheme vanish on its image. -/
theorem supportOutside_of_isZero_restrictDModules {D : X.left.Opens} (hj : j.left.opensRange = D)
    {C : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hC : IsZero ((restrictDModules j).mapDerivedCategory.obj C)) :
    supportOutside D (differentialOperatorSheaf X) C := by
  have key : ∀ i, IsZeroOn ((homologyFunctor _ i).obj C) D := fun i W hW => ⟨fun a b => by
    have hz := (isZero_restrictDModules_iff j _).1 (IsZero.of_iso
      ((homologyFunctor _ i).map_isZero hC)
      (((restrictDModules j).mapDerivedHomologyIso i).app C).symm) W (hj ▸ hW)
    rw [hz a, hz b]⟩
  exact supportOutside_of_isZero_stalkAb_homology (X := X.left.toTopCat) (U := D)
    fun i _ hx => Semipurity.isZero_stalkAb_of_isZeroOn (key i) hx

variable [Smooth V.hom] [Smooth X.hom] {D : X.left.Opens}
  (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W)) (hj : j.left.opensRange = D)
  {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf X)).app K)]

include hD hj hK

/-- **The support of a class into a module determined on `D` is read there.** -/
theorem factorsOutside_of_restrict_local {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} (hU : U ≤ D) {U' : V.left.Opens} (hU' : ∀ y, j.left y ∈ U → y ∈ U')
    {m : ℕ} (a : Ext O K m)
    (h : FactorsOutside U' (a.mapExactFunctor (restrictDModules j)).hom) :
    FactorsOutside U a.hom := by
  refine factorsOutside_of_map (U' := U') (restrictDModules j)
    (restrictDModulesDirectImageAdjunction j)
    (fun M hM x hx => by
      obtain ⟨y, rfl⟩ := hj.symm.le (hU hx)
      exact isZero_stalkAb_of_restrictDModules j (hM y (hU' y hx)))
    (fun C hC f => eq_zero_of_supportOutside_of_isIso_unit
      (structureToDifferentialOperatorSheaf X) _ hD hK
      (supportOutside_of_isZero_restrictDModules j hj hC) _ f) ?_
  rw [Ext.mapExactFunctor_hom, ShiftedHom.map] at h
  simpa using (((h.comp ((shiftFunctor _ (m : ℤ)).map
      (((restrictDModules j).mapDerivedCategorySingleFunctor 0).inv.app K))).comp
      (((restrictDModules j).mapDerivedCategory.commShiftIso (m : ℤ)).inv.app _))
        ).precomp (((restrictDModules j).mapDerivedCategorySingleFunctor 0).hom.app O)

/-- **A class which on `D` is the Gysin image of a supported class has, followed by a class into a
module determined on `D`, the support of that image.** -/
theorem factorsOutside_comp_of_gysinClass_local {P : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology P) RingCat.{u}} {V₁ : Opens P}
    (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} (differentialOperatorSheaf V)) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {U' : V.left.Opens}
    (hG : ∀ M, (∀ x ∈ V₁, IsZero ((SheafOfModules.stalkAb R x).obj M)) →
      ∀ y ∈ U', IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf V) y).obj (G.obj M)))
    {O L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} (hU : U ≤ D) (hU' : ∀ y, j.left y ∈ U → y ∈ U')
    {O₁ M : SheafOfModules.{u} R} {d m n : ℕ}
    (γ : Ext ((restrictDModules j).obj O) (G.obj O₁) d) (h : d + m = n) {a : Ext O₁ M m}
    (ha : FactorsOutside V₁ a.hom) (φ : (restrictDModules j).obj L ≅ G.obj M) (ξ : Ext O L n)
    (hξ : (ξ.mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n) =
      gysinClass G γ h a) {e r : ℕ} (c : Ext L K e) (hr : n + e = r) :
    FactorsOutside U (ξ.comp c hr).hom := by
  refine factorsOutside_of_restrict_local j hD hj hK hU hU' _ ?_
  have h0 := factorsOutside_comp_of_sub_gysinClass G hG γ h ha (gysinClass G γ h a)
    ((Ext.mk₀ φ.inv).comp (c.mapExactFunctor (restrictDModules j)) (zero_add e))
    hr (by simp)
  rwa [← hξ, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, φ.hom_inv_id,
    Ext.mk₀_id_comp, ← Ext.mapExactFunctor_comp] at h0

end LanglandsSatake

end
