/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Frames

/-!
# Frames of tensor products

The frame cocycles for an object form a commutative group.  The tensor product of two line bundles
with frames has a frame with the product of the cocycles.

## Main definitions

* `AlgebraicGeometry.StackModule.powSection L s m`: the tensor powers of a section.

## Main results

* `AlgebraicGeometry.FrameCocycle.exists_isFrame`: every generator is a frame.
* `AlgebraicGeometry.FrameCocycle.IsFrame.tensor`, `AlgebraicGeometry.FrameCocycle.IsFrame.pow`
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open StatementNotions
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}

/-- Two generators differ by a unit. -/
theorem Scheme.Modules.IsGenerator.exists_units_smul {X : Scheme.{u}} {M : X.Modules}
    {U : X.Opens} {e e' : Γ(M, U)} (he : IsGenerator M e) (he' : IsGenerator M e') :
    ∃ r : Γ(X, U)ˣ, e' = r.val • e := by
  obtain ⟨r, hr⟩ := (he U le_rfl).2 e'
  obtain ⟨s, hs⟩ := (he' U le_rfl).2 e
  simp only [res_self] at hr hs
  refine ⟨⟨r, s, he'.smul_injective ?_, he.smul_injective ?_⟩, hr.symm⟩
  · rw [mul_smul, hs, hr, one_smul]
  · rw [mul_smul, hr, hs, one_smul]

namespace StackModule

variable (L : StackModule p) {y' y : Y}

/-- The tensor powers of a section. -/
def powSection (s : Γ(L.obj y, ⊤)) : ∀ m, Γ((L.tensorPow m).obj y, ⊤)
  | 0 => pullbackSectionHom (p.obj y).hom _ (V := ⊤) le_rfl (oneSection B)
  | m + 1 => tmul (powSection s m) s

variable {L}

/-- The inverse image of a power. -/
theorem restrictSection_powSection (f : y' ⟶ y) (s : Γ(L.obj y, ⊤)) : ∀ m,
    restrictSection (L.tensorPow m) f (L.powSection s m) = L.powSection (restrictSection L f s) m
  | 0 => restrictSection_const f _ _
  | m + 1 => (restrictSection_tmul f _ _).trans (by rw [restrictSection_powSection f s m]; rfl)

/-- The powers of a multiple. -/
theorem powSection_smul (r : Γ((p.obj y).left, ⊤)) (s : Γ(L.obj y, ⊤)) :
    ∀ m, L.powSection (r • s) m = r ^ m • L.powSection s m
  | 0 => by rw [pow_zero, one_smul]; rfl
  | m + 1 => by
    change tmul (L.powSection (r • s) m) (r • s) = _
    rw [powSection_smul r s m, smul_tmul_left, tmul_smul_right, smul_smul, ← pow_succ]
    rfl

/-- The powers of a generator are generators. -/
theorem isGenerator_powSection {s : Γ(L.obj y, ⊤)} (hs : IsGenerator (L.obj y) s) :
    ∀ m, IsGenerator ((L.tensorPow m).obj y) (L.powSection s m)
  | 0 => (isGenerator_oneSection B).pullback_top _
  | m + 1 => (isGenerator_powSection hs m).tmul hs

end StackModule

namespace FrameCocycle

/-- Cocycles with the same units are equal. -/
@[ext]
theorem ext {c c' : FrameCocycle p a} (h : ∀ {z : Y} (f g : z ⟶ a), c.unit f g = c'.unit f g) :
    c = c' := by
  cases c
  cases c'
  congr 1
  funext z f g
  exact h f g

instance : CommGroup (FrameCocycle p a) where
  mul c c' :=
    { unit f g := c.unit f g * c'.unit f g
      map_unit h f g := by rw [Units.val_mul, map_mul, c.map_unit, c'.map_unit, ← Units.val_mul]
      mul_unit f g k := by rw [mul_mul_mul_comm, c.mul_unit, c'.mul_unit] }
  one :=
    { unit _ _ := 1
      map_unit _ _ _ := map_one _
      mul_unit _ _ _ := one_mul _ }
  inv c :=
    { unit f g := (c.unit f g)⁻¹
      map_unit h f g := congrArg (fun u : _ˣ => u⁻¹.val)
        (Units.ext (c.map_unit h f g) : Units.map (p.map h).left.appTop.hom.toMonoidHom
          (c.unit f g) = c.unit (h ≫ f) (h ≫ g))
      mul_unit f g k := by rw [← mul_inv, c.mul_unit] }
  mul_assoc _ _ _ := ext fun _ _ => mul_assoc _ _ _
  one_mul _ := ext fun _ _ => one_mul _
  mul_one _ := ext fun _ _ => mul_one _
  inv_mul_cancel _ := ext fun _ _ => inv_mul_cancel _
  mul_comm _ _ := ext fun _ _ => mul_comm _ _

/-- The units of a product. -/
theorem mul_unit_apply (c c' : FrameCocycle p a) {z : Y} (f g : z ⟶ a) :
    (c * c').unit f g = c.unit f g * c'.unit f g :=
  rfl

/-- The units of the trivial cocycle. -/
theorem one_unit_apply {z : Y} (f g : z ⟶ a) : (1 : FrameCocycle p a).unit f g = 1 :=
  rfl

/-- The units of a power. -/
theorem pow_unit_apply (c : FrameCocycle p a) {z : Y} (f g : z ⟶ a) (m : ℕ) :
    (c ^ m).unit f g = c.unit f g ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_unit_apply]
  | succ m ih => rw [pow_succ, pow_succ, mul_unit_apply, ih]

variable {L L' : StackModule p} {e : Γ(L.obj a, ⊤)} {e' : Γ(L'.obj a, ⊤)}

/-- **Every generator of a line bundle is a frame.** -/
theorem exists_isFrame (hL : L.IsLineBundle) (he : IsGenerator (L.obj a) e) :
    ∃ c : FrameCocycle p a, c.IsFrame L e := by
  have key {z : Y} (f g : z ⟶ a) : ∃ u : Γ((p.obj z).left, ⊤)ˣ,
      restrictSection L g e = u.val • restrictSection L f e :=
    (isGenerator_restrictSection hL f he).exists_units_smul (isGenerator_restrictSection hL g he)
  choose u hu using @key
  have hinj {z : Y} (f : z ⟶ a) {r s : Γ((p.obj z).left, ⊤)ˣ}
      (h : r.val • restrictSection L f e = s.val • restrictSection L f e) : r = s :=
    Units.ext ((isGenerator_restrictSection hL f he).smul_injective h)
  refine ⟨⟨u, fun {z' z} h f g => ?_, fun f g k => hinj f ?_⟩, he, hu⟩
  · refine (isGenerator_restrictSection hL (h ≫ f) he).smul_injective ?_
    rw [← hu, restrictSection_comp h hL, restrictSection_comp h hL, hu f g, restrictSection_smul]
  · rw [← hu, hu g k, hu f g, Units.val_mul, smul_smul, mul_comm]

namespace IsFrame

variable {c c' : FrameCocycle p a}

/-- The frame of a tensor product. -/
theorem tensor (h : c.IsFrame L e) (h' : c'.IsFrame L' e') :
    (c * c').IsFrame (L.tensor L') (tmul e e') where
  isGenerator := h.isGenerator.tmul h'.isGenerator
  restrict_eq f g := by
    refine (restrictSection_tmul g _ _).trans (Eq.trans ?_
      (congrArg (_ • ·) (restrictSection_tmul f _ _)).symm)
    rw [h.restrict_eq f g, h'.restrict_eq f g, smul_tmul_left, tmul_smul_right, smul_smul]
    rfl

/-- The frame of a tensor power. -/
theorem pow (h : c.IsFrame L e) (m : ℕ) : (c ^ m).IsFrame (L.tensorPow m) (L.powSection e m) where
  isGenerator := StackModule.isGenerator_powSection h.isGenerator m
  restrict_eq f g := by
    rw [StackModule.restrictSection_powSection, StackModule.restrictSection_powSection,
      h.restrict_eq f g, StackModule.powSection_smul, pow_unit_apply, Units.val_pow_eq_pow_val]

end IsFrame

variable (p a) in
/-- The frame of the structure sheaf. -/
theorem isFrame_const : (1 : FrameCocycle p a).IsFrame (StackModule.const p (structureModule B))
    (pullbackSectionHom (p.obj a).hom _ (V := ⊤) le_rfl (oneSection B)) where
  isGenerator := (isGenerator_oneSection B).pullback_top _
  restrict_eq f g := by
    rw [one_unit_apply, Units.val_one, one_smul]
    exact (restrictSection_const g _ _).trans (restrictSection_const f _ _).symm

end FrameCocycle

end AlgebraicGeometry
