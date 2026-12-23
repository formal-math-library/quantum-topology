/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolumePullback

/-!
# Volume forms trivialise determinants

An alternating form on the sections of a module on a scheme that commutes with restriction is a map
from the determinant to the structure sheaf. It is an isomorphism if the module has local frames of
unit volume, and commutes with pullback as soon as the forms do.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.VolumeForm M r`: alternating forms of degree `r`.
* `AlgebraicGeometry.Scheme.Modules.VolumeForm.toHom`: the map from the determinant.

## Main results

* `AlgebraicGeometry.Scheme.Modules.VolumeForm.isIso_toHom`
* `AlgebraicGeometry.Scheme.Modules.VolumeForm.pullback_map_toHom`
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge (IsFrame frameMap)

namespace AlgebraicGeometry.Scheme.Modules

/-- The sections of the structure presheaf, read through `forget₂`, form a commutative ring. -/
local instance {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}} (U : Cᵒᵖ) :
    CommRing ((R ⋙ forget₂ _ RingCat).obj U) :=
  inferInstanceAs (CommRing (R.obj U))

/-- The sections of the structure sheaf of rings form a commutative ring. -/
local instance commRingSections {Z : Scheme.{u}} (U : (Opens Z)ᵒᵖ) :
    CommRing (Z.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(Z, U.unop))

/-- Alternating forms on the sections of a module that commute with restriction. -/
structure VolumeForm {X : Scheme.{u}} (M : X.Modules) (r : ℕ) where
  /-- The form on the sections over an open subset. -/
  form (U : X.Opens) : Γ(M, U) [⋀^Fin r]→ₗ[Γ(X, U)] Γ(X, U)
  form_res {U V : X.Opens} (i : V ⟶ U) (m : Fin r → Γ(M, U)) :
    form V (fun j ↦ M.presheaf.map i.op (m j)) = X.presheaf.map i.op (form U m)

namespace VolumeForm

variable {X Y : Scheme.{u}} {M : X.Modules} {r : ℕ}

/-- The map from the determinant to the structure sheaf. -/
def toHom (ω : VolumeForm M r) : det M r ⟶ structureModule X :=
  sheafifyLift (_root_.PresheafOfModules.exteriorPowerDesc (R := X.presheaf) (M := M.val)
    (Q := (structureModule X).val) r (fun U ↦ ω.form U.unop) fun _ _ f m ↦ ω.form_res f.unop m)

/-- The value of the map on a wedge of sections. -/
theorem toHom_wedge (ω : VolumeForm M r) (U : X.Opens) (m : Fin r → Γ(M, U)) :
    ω.toHom.app U (wedge (exteriorPower.ιMulti Γ(X, U) r m)) = ω.form U m :=
  (sheafifyLift_wedge _ U _).trans (ModuleCat.exteriorPower.desc_mk _ _)

/-- The map is an isomorphism if there are local frames of unit volume. -/
theorem isIso_toHom (ω : VolumeForm M r) (h : ∀ x : X, ∃ (U : X.Opens) (e : Fin r → Γ(M, U)),
    x ∈ U ∧ IsFrame M e ∧ IsUnit (ω.form U e)) : IsIso ω.toHom := by
  refine isIso_of_frames _ fun x ↦ ?_
  obtain ⟨U, e, hx, he, hu⟩ := h x
  refine ⟨U, hx, Fin 1, inferInstance, _, he.det, fun V hV ↦ ?_⟩
  have hu' : IsUnit (resRing hV (ω.form U e)) := hu.map (resRing hV)
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mp
    ((Units.mulRight_bijective hu'.unit).comp (Equiv.funUnique (Fin 1) Γ(X, V)).bijective)
  rw [frameMap, Fintype.sum_unique, toHom_wedge]
  rfl

/-- The map commutes with pullback if the forms do. -/
theorem pullback_map_toHom (g : X ⟶ Y) {N : Y.Modules} (ω : VolumeForm N r) (ω' : VolumeForm M r)
    (c : N ⟶ (pushforward g).obj M)
    (hc : ∀ (U : Y.Opens) (m : Fin r → Γ(N, U)),
      ω'.form (g ⁻¹ᵁ U) (fun j ↦ c.app U (m j)) = g.app U (ω.form U m)) :
    (pullback g).map ω.toHom ≫ unitPullback g =
      detPullback g N r ≫
        detMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c) r ≫ ω'.toHom := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine (Adjunction.homEquiv_naturality_left _ _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_naturality_right _ _ _).symm)
  refine Eq.trans ?_ (congrArg
    (· ≫ (pushforward g).map (detMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c) r ≫
      ω'.toHom))
    (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) _).symm)
  refine det_hom_ext fun U m ↦ ?_
  have hunit (a : Γ(Y, U)) : ((pullbackPushforwardAdjunction g).homEquiv _ _
      (unitPullback g)).app U a = g.app U a :=
    congrArg (fun φ : structureModule Y ⟶ _ ↦ φ.app U a)
      (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) _)
  refine (congrArg _ (ω.toHom_wedge U m)).trans ((hunit _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z ↦ ω'.toHom.app (g ⁻¹ᵁ U)
    ((detMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c) r).app (g ⁻¹ᵁ U) z))
    (sheafifyLift_wedge _ U (exteriorPower.ιMulti Γ(Y, U) r m))).symm
  refine Eq.trans ?_ (congrArg _ (congrArg _ (ModuleCat.exteriorPower.desc_mk _ m))).symm
  refine Eq.trans ?_ (congrArg _ (detMap_wedge _ (g ⁻¹ᵁ U) _)).symm
  refine Eq.trans ?_ (ω'.toHom_wedge (g ⁻¹ᵁ U) _).symm
  have hadj (x : Γ(N, U)) : (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c).app
      (g ⁻¹ᵁ U) (pullbackSec g N U x) = c.app U x :=
    congrArg (fun φ : N ⟶ (pushforward g).obj M ↦ φ.app U x)
      (((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
        (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) c))
  simp only [hadj]
  exact (hc U m).symm

end VolumeForm

end AlgebraicGeometry.Scheme.Modules
