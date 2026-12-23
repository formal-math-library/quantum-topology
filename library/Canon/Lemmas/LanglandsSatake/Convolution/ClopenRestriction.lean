/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ConstantClasses
import Canon.Lemmas.LanglandsSatake.Fibre.WeightPointFibre

/-!
# Classes into modules living on an open-closed part

For a quasi-coherent module that vanishes off an open-closed part, restriction to the part is
bijective on the classes into it.

## Main results

* `LanglandsSatake.bijective_mapExactFunctor_restrictDModules_of_isClosed`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

/-- A left adjoint is faithful on maps into a retract of the image of its adjoint. -/
theorem eq_of_map_eq_of_unit_retraction {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {A B : C} {r : G.obj (F.obj B) ⟶ B}
    (hr : adj.unit.app B ≫ r = 𝟙 B) {f g : A ⟶ B} (h : F.map f = F.map g) : f = g := by
  rw [← Category.comp_id f, ← hr, ← Category.comp_id g, ← hr]
  simp only [← Category.assoc]
  erw [adj.unit.naturality f, adj.unit.naturality g]
  simp only [Functor.comp_map, h]

section Hom

universe w w' t t'

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {D : Type*} [Category* D] [Abelian D] [HasExt.{w'} D] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Classes with equal images have equal images in the derived category. -/
theorem map_hom_eq_of_mapExactFunctor_eq {A B : C} {n : ℕ} {x y : Ext A B n}
    (h : x.mapExactFunctor F = y.mapExactFunctor F) :
    F.mapDerivedCategory.map x.hom = F.mapDerivedCategory.map y.hom := by
  have h' := congrArg Ext.hom h
  rw [Ext.mapExactFunctor_hom, Ext.mapExactFunctor_hom] at h'
  simp only [ShiftedHom.map, cancel_epi] at h'
  exact (cancel_mono _).1 ((cancel_mono _).1 h')

end Hom

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {V Z : Over (Spec (CommRingCat.of k))} (j : V ⟶ Z)
  [IsOpenImmersion j.left] [Smooth V.hom] [Smooth Z.hom]

/-- **Restriction to an open-closed part is bijective on classes into modules living there.** -/
theorem bijective_mapExactFunctor_restrictDModules_of_isClosed
    (hj : IsClosed (Set.range j.left))
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hB : isQuasicoherentDModule Z B)
    (hB₀ : IsZeroOn B ⟨(Set.range j.left)ᶜ, hj.isOpen_compl⟩) (n : ℕ) :
    Function.Bijective fun x : Ext A B n => x.mapExactFunctor (restrictDModules j) := by
  let D := j.left.opensRange
  have : IsClosedImmersion D.ι :=
    IsClosedImmersion.of_isPreimmersion D.ι (by rw [Scheme.Opens.range_ι]; exact hj)
  have := isIso_extendFromOpenUnit_of_isZeroOn (D := D)
    (D' := ⟨(Set.range j.left)ᶜ, hj.isOpen_compl⟩)
    (Opens.ext (Set.union_compl_self _)) hB₀
  have hD : ∀ W : Z.left.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ W) := fun W hW => by
    have h := hW.preimage D.ι
    rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h
  let F := restrictDModules j
  let adj := restrictDModulesDirectImageAdjunction j
  refine ⟨fun x y hxy => ?_, fun y => exists_mapExactFunctor_eq_of_local F adj
    (fun C hC f => eq_zero_of_supportOutside_of_isIso_unit (structureToDifferentialOperatorSheaf Z)
      D hD hB
      (supportOutside_of_isZero_restrictDModules j rfl hC) _ f) y⟩
  obtain ⟨r, hr⟩ := exists_unit_app_comp_eq_id F adj
    (B := ((singleFunctor _ 0).obj B)⟦(n : ℤ)⟧)
    (fun C hC f => eq_zero_of_supportOutside_of_isIso_unit (structureToDifferentialOperatorSheaf Z)
      D hD hB
      (supportOutside_of_isZero_restrictDModules j rfl hC) _ f)
  exact Ext.ext (eq_of_map_eq_of_unit_retraction adj hr (map_hom_eq_of_mapExactFunctor_eq F hxy))

end LanglandsSatake

end
