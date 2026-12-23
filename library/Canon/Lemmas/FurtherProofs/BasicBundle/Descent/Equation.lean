/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Regular
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections

/-!
# Frame cocycles from equations

Let `a` be a smooth surjection from a scheme to a stack and `φ` a function on this scheme that is
no zero divisor.  If the two inverse images of `φ` on the product of the atlas with itself differ by
a unit, then this unit comes from a frame cocycle.

## Main results

* `AlgebraicGeometry.FrameCocycle.exists_of_isRegularFunction`: **the cocycle of an equation.**
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open Functor.IsFiberedInGroupoids StatementNotions Scheme
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}

namespace FrameCocycle

variable (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)

/-- The map to the product given by maps to the factors. -/
def coverLift {z y : Y} (f : z ⟶ a) (g : z ⟶ y) : z ⟶ cover ha y :=
  (isLimitCover ha y).lift (BinaryFan.mk f g)

/-- The first component of a map to the product. -/
@[reassoc (attr := simp)]
theorem coverLift_frame {z y : Y} (f : z ⟶ a) (g : z ⟶ y) : coverLift ha f g ≫ frame ha y = f :=
  (isLimitCover ha y).fac _ ⟨.left⟩

/-- The second component of a map to the product. -/
@[reassoc (attr := simp)]
theorem coverLift_proj {z y : Y} (f : z ⟶ a) (g : z ⟶ y) : coverLift ha f g ≫ proj ha y = g :=
  (isLimitCover ha y).fac _ ⟨.right⟩

/-- **A regular function whose inverse images differ by a unit** gives a cocycle. -/
theorem exists_of_isRegularFunction {φ : Γ((p.obj a).left, ⊤)} (hφ : IsRegularFunction φ)
    {u : Γ((p.obj (cover ha a)).left, ⊤)ˣ} (hu : (p.map (frame ha a)).left.appTop φ =
      u.val * (p.map (proj ha a)).left.appTop φ) :
    ∃ c : FrameCocycle p a, c.unit (frame ha a) (proj ha a) = u ∧ ∀ {z : Y} (f g : z ⟶ a),
      (p.map f).left.appTop φ = (c.unit f g).val * (p.map g).left.appTop φ := by
  have map_comp {z y x : Y} (f : z ⟶ y) (g : y ⟶ x) (r : Γ((p.obj x).left, ⊤)) :
      (p.map (f ≫ g)).left.appTop r = (p.map f).left.appTop ((p.map g).left.appTop r) := by
    rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  let v {z : Y} (f g : z ⟶ a) : Γ((p.obj z).left, ⊤)ˣ :=
    Units.map (p.map (coverLift ha f g)).left.appTop.hom.toMonoidHom u
  have hv {z : Y} (f g : z ⟶ a) :
      (p.map f).left.appTop φ = (v f g).val * (p.map g).left.appTop φ := by
    have h1 := congrArg (p.map (coverLift ha f g)).left.appTop hu
    rw [map_mul, ← map_comp, ← map_comp, coverLift_frame, coverLift_proj] at h1
    exact h1
  have hmap {z' z : Y} (h : z' ⟶ z) (f g : z ⟶ a) :
      (p.map h).left.appTop (v f g).val = (v (h ≫ f) (h ≫ g)).val := by
    have h1 : h ≫ coverLift ha f g = coverLift ha (h ≫ f) (h ≫ g) :=
      hom_ext_cover ha (by simp) (by simp)
    refine (map_comp h (coverLift ha f g) u.val).symm.trans ?_
    rw [h1]
    rfl
  have hu' : v (frame ha a) (proj ha a) = u := by
    have h1 : coverLift ha (frame ha a) (proj ha a) = 𝟙 _ :=
      hom_ext_cover ha (by simp) (by simp)
    refine Units.ext (?_ : (p.map (coverLift ha _ _)).left.appTop u.val = u.val)
    rw [h1, p.map_id, Over.id_left, Scheme.Hom.id_appTop]
    rfl
  refine ⟨⟨v, fun h f g => hmap h f g, fun {z} f g k => ?_⟩, hu', hv⟩
  let q₁ := frame ha (cover ha a)
  let q₂ := proj ha (cover ha a) ≫ frame ha a
  let q₃ := proj ha (cover ha a) ≫ proj ha a
  have hq : (v q₁ q₂).val * (v q₂ q₃).val = (v q₁ q₃).val := by
    have : Smooth (p.map q₃).left := by
      rw [p.map_comp, Over.comp_left]
      infer_instance
    refine (hφ.appTop (p.map q₃).left).eq_of_mul_eq ?_
    rw [mul_assoc, ← hv, ← hv, ← hv]
  let l := coverLift ha f (coverLift ha g k)
  have h₁ : l ≫ q₁ = f := by simp [l, q₁]
  have h₂ : l ≫ q₂ = g := by simp [l, q₂]
  have h₃ : l ≫ q₃ = k := by simp [l, q₃]
  have h4 := congrArg (p.map l).left.appTop hq
  rw [map_mul, hmap, hmap, hmap, h₁, h₂, h₃] at h4
  exact Units.ext h4

end FrameCocycle

end AlgebraicGeometry
