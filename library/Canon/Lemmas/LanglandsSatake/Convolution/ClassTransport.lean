/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.StepComparison
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Values of universal classes through classes injective on endomorphisms

Let `τ : R M ⟶ Σ M` be a class through which maps of `M` are the classes out of `R M` and let the
class `c : R M ⟶ Y` be injective on the endomorphisms of `M`, which have finite dimension.  Then
an object `Y` isomorphic to `Σ M` has one isomorphism with it carrying `c` to `τ`.  Along an exact
functor bijective on classes, lifts along a class pass to the class it comes from.

## Main results

* `LanglandsSatake.exists_iso_comp_eq`
* `LanglandsSatake.finrank_eq_of_universal`
* `LanglandsSatake.exists_mapExactFunctor_eq_lift`
-/

noncomputable section

universe w w' v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {B : Type u} [Category.{v} B] [Preadditive B] {C : Type u'} [Category.{v'} C] [Abelian C]
  [HasExt.{w} C] (k : Type*) [Field k] [Linear k B] {R S : B ⥤ C} {M : B} {d : ℕ}
  (τ : Ext.{w} (R.obj M) (S.obj M) d)

/-- **The isomorphism carrying `c` to a universal class.** -/
theorem exists_iso_comp_eq [R.Additive] [FiniteDimensional k (M ⟶ M)] {Y : C}
    (c : Ext.{w} (R.obj M) Y d)
    (hτ : ∀ f : M ⟶ M, (Ext.mk₀ (R.map f)).comp τ (zero_add d) =
      τ.comp (Ext.mk₀ (S.map f)) (add_zero d))
    (hb : Function.Bijective fun g : M ⟶ M => (Ext.mk₀ (R.map g)).comp τ (zero_add d))
    (hc : Function.Injective fun z : M ⟶ M => (Ext.mk₀ (R.map z)).comp c (zero_add d))
    (θ : Y ≅ S.obj M) :
    ∃ θ' : Y ≅ S.obj M, c.comp (Ext.mk₀ θ'.hom) (add_zero d) = τ := by
  obtain ⟨a, ha⟩ := hb.2 (c.comp (Ext.mk₀ θ.hom) (add_zero d))
  dsimp only at ha
  have hinj : Function.Injective (Linear.rightComp k M a) := fun z z' h => hc (by
    have h' : (Ext.mk₀ (R.map (z ≫ a))).comp τ (zero_add d) =
        (Ext.mk₀ (R.map (z' ≫ a))).comp τ (zero_add d) :=
      congrArg (fun x : M ⟶ M => (Ext.mk₀ (R.map x)).comp τ (zero_add d)) h
    simp only [R.map_comp, ← Ext.mk₀_comp_mk₀_assoc, ha,
      ← Ext.comp_assoc_of_third_deg_zero] at h'
    have h'' := congrArg (fun x => x.comp (Ext.mk₀ θ.inv) (add_zero d)) h'
    simpa using h'')
  obtain ⟨b, hba⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 M)
  change b ≫ a = 𝟙 M at hba
  have hab := Linear.comp_eq_id_symm k hba
  let e : S.obj M ≅ S.obj M := S.mapIso ⟨b, a, hba, hab⟩
  refine ⟨θ ≪≫ e, ?_⟩
  rw [Iso.trans_hom, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, ← ha,
    Ext.comp_assoc_of_third_deg_zero, show e.hom = S.map b from rfl, ← hτ,
    Ext.mk₀_comp_mk₀_assoc, ← R.map_comp, hab, R.map_id, Ext.mk₀_id_comp]

/-- The classes into isomorphic objects have the dimension of the endomorphisms. -/
theorem finrank_eq_of_universal [Linear k C] [R.Additive] [R.Linear k]
    [FiniteDimensional k (M ⟶ M)] {X Y : C} (a : X ≅ R.obj M) (b : Y ≅ S.obj M)
    (hb : Function.Bijective fun g : M ⟶ M => (Ext.mk₀ (R.map g)).comp τ (zero_add d)) :
    FiniteDimensional k (Ext.{w} X Y d) ∧
      Module.finrank k (Ext.{w} X Y d) = Module.finrank k (M ⟶ M) := by
  let e : Ext.{w} (R.obj M) (S.obj M) d → Ext.{w} X Y d := fun x =>
    (Ext.mk₀ a.hom).comp (x.comp (Ext.mk₀ b.inv) (add_zero d)) (zero_add d)
  have he : Function.Bijective e := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun y => (Ext.mk₀ a.inv).comp (y.comp (Ext.mk₀ b.hom) (add_zero d)) (zero_add d),
        fun x => ?_, fun y => ?_⟩
    · simp only [e]
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
        Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
        Ext.comp_mk₀_id]
    · simp only [e]
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
        Ext.mk₀_id_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
        Ext.comp_mk₀_id]
  let L : (M ⟶ M) →ₗ[k] Ext.{w} X Y d :=
    { toFun := fun g => e ((Ext.mk₀ (R.map g)).comp τ (zero_add d))
      map_add' := fun g g' => by
        simp only [e, R.map_add, Ext.mk₀_add, Ext.add_comp, Ext.comp_add]
      map_smul' := fun r g => by
        simp only [e, R.map_smul, Ext.mk₀_smul, Ext.smul_comp, Ext.comp_smul, RingHom.id_apply] }
  have hL : Function.Bijective L := he.comp hb
  exact ⟨(LinearEquiv.ofBijective L hL).finiteDimensional,
    (LinearEquiv.ofBijective L hL).finrank_eq.symm⟩

section Image

variable {C₀ : Type u''} [Category.{v''} C₀] [Abelian C₀] [HasExt.{w'} C₀] (Z : C₀ ⥤ C)
  [Z.Additive] [PreservesFiniteLimits Z] [PreservesFiniteColimits Z] {P₀ X₀ X₁ : C₀} {m : ℕ}

/-- **Lifts pass to the class a class comes from**, along a functor bijective on classes. -/
theorem exists_mapExactFunctor_eq_lift
    (hX : Function.Surjective fun y : Ext.{w'} X₀ X₁ m => y.mapExactFunctor Z)
    (hP : Function.Injective fun y : Ext.{w'} P₀ X₁ m => y.mapExactFunctor Z)
    (hfull : Function.Surjective fun f : P₀ ⟶ X₀ => Z.map f)
    {F Y : C} (θ : F ≅ Z.obj X₀) (θ' : Y ≅ Z.obj X₁) (κ : Ext.{w} F Y m)
    (hκ : ∀ χ : Ext.{w} (Z.obj P₀) Y m, ∃ z, (Ext.mk₀ z).comp κ (zero_add m) = χ) :
    ∃ κ₀ : Ext.{w'} X₀ X₁ m,
      (Ext.mk₀ θ.hom).comp (κ₀.mapExactFunctor Z) (zero_add m) =
          κ.comp (Ext.mk₀ θ'.hom) (add_zero m) ∧
        ∀ χ : Ext.{w'} P₀ X₁ m, ∃ z, (Ext.mk₀ z).comp κ₀ (zero_add m) = χ := by
  obtain ⟨κ₀, hκ₀⟩ := hX ((Ext.mk₀ θ.inv).comp (κ.comp (Ext.mk₀ θ'.hom) (add_zero m)) (zero_add m))
  dsimp only at hκ₀
  refine ⟨κ₀, by rw [hκ₀]; simp, fun χ => ?_⟩
  obtain ⟨z, hz⟩ := hκ ((χ.mapExactFunctor Z).comp (Ext.mk₀ θ'.inv) (add_zero m))
  obtain ⟨z₀, hz₀⟩ := hfull (z ≫ θ.hom)
  refine ⟨z₀, hP ?_⟩
  dsimp only at hz₀ ⊢
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hκ₀, hz₀, Ext.mk₀_comp_mk₀_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Ext.comp_assoc_of_third_deg_zero, hz,
    Ext.comp_assoc_of_third_deg_zero]
  simp

end Image

end LanglandsSatake

end
