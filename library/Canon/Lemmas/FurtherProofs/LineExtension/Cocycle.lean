/-
Frame cocycles from functions without common divisors.
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.ObjectFunctions
import Canon.Lemmas.FurtherProofs.LineExtension.PrimitiveFunctions

/-!
# Frame cocycles from primitive functions

Let `a` be a smooth surjection from a scheme to a stack, and consider finitely many functions on
this scheme without common divisors. If their two inverse images on the product of the atlas with
itself are proportional, then the factor comes from a frame cocycle.

## Main results

* `AlgebraicGeometry.FrameCocycle.exists_of_isPrimitiveFamily`
-/

universe u v w

open CategoryTheory AlgebraicGeometry LineExtension

namespace AlgebraicGeometry.FrameCocycle

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}
  (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a) {ι : Type*} [Finite ι]
  {b : ι → Γ((p.obj a).left, ⊤)}

/-- **Primitive functions whose inverse images are proportional** change by a cocycle. -/
theorem exists_of_isPrimitiveFamily (hb : IsPrimitiveFamily b)
    (h : ∀ i j, (p.map (frame ha a)).left.appTop (b i) * (p.map (proj ha a)).left.appTop (b j) =
      (p.map (frame ha a)).left.appTop (b j) * (p.map (proj ha a)).left.appTop (b i)) :
    ∃ c : FrameCocycle p a, ∀ {z : Y} (f g : z ⟶ a) (i : ι),
      (p.map f).left.appTop (b i) = (c.unit f g).val * (p.map g).left.appTop (b i) := by
  have hproj := (hb.appTop (p.map (proj ha a)).left).isPrimitive
  obtain ⟨r, hr, -⟩ := hproj _ h
  let σ := coverLift ha (proj ha a) (frame ha a)
  have hσ : (p.map σ).left.appTop r * r = 1 := by
    refine (hproj _ fun i j ↦ mul_comm _ _).unique (fun i ↦ ?_) fun i ↦ one_mul _
    have h1 := congrArg (p.map σ).left.appTop (hr i)
    rw [map_mul, ← appTop_map_comp, ← appTop_map_comp, coverLift_frame, coverLift_proj] at h1
    rw [mul_assoc, hr, h1]
  let u : Γ((p.obj (cover ha a)).left, ⊤)ˣ := .mkOfMulEqOne r _ ((mul_comm _ _).trans hσ)
  let v {z : Y} (f g : z ⟶ a) : Γ((p.obj z).left, ⊤)ˣ :=
    Units.map (p.map (coverLift ha f g)).left.appTop.hom.toMonoidHom u
  have hv {z : Y} (f g : z ⟶ a) (i : ι) :
      (p.map f).left.appTop (b i) = (v f g).val * (p.map g).left.appTop (b i) := by
    have h1 := congrArg (p.map (coverLift ha f g)).left.appTop (hr i)
    rw [map_mul, ← appTop_map_comp, ← appTop_map_comp, coverLift_frame, coverLift_proj] at h1
    exact h1.symm
  have hmap {z' z : Y} (h : z' ⟶ z) (f g : z ⟶ a) :
      (p.map h).left.appTop (v f g).val = (v (h ≫ f) (h ≫ g)).val := by
    have h1 : h ≫ coverLift ha f g = coverLift ha (h ≫ f) (h ≫ g) :=
      hom_ext_cover ha (by simp) (by simp)
    refine (appTop_map_comp h (coverLift ha f g) u.val).symm.trans ?_
    rw [h1]
    rfl
  refine ⟨⟨v, fun h f g => hmap h f g, fun {z} f g k => ?_⟩, hv⟩
  let q₁ := frame ha (cover ha a)
  let q₂ := proj ha (cover ha a) ≫ frame ha a
  let q₃ := proj ha (cover ha a) ≫ proj ha a
  have hq : (v q₁ q₂).val * (v q₂ q₃).val = (v q₁ q₃).val := by
    have : Smooth (p.map q₃).left := by
      rw [p.map_comp, Over.comp_left]
      infer_instance
    refine ((hb.appTop (p.map q₃).left).isPrimitive _ fun i j ↦ ?_).unique (fun i ↦ ?_) fun i ↦
      (hv q₁ q₃ i).symm
    · rw [hv q₁ q₃ i, hv q₁ q₃ j]
      ring
    · rw [mul_assoc, ← hv, ← hv]
  let l := coverLift ha f (coverLift ha g k)
  have h₁ : l ≫ q₁ = f := by simp [l, q₁]
  have h₂ : l ≫ q₂ = g := by simp [l, q₂]
  have h₃ : l ≫ q₃ = k := by simp [l, q₃]
  have h4 := congrArg (p.map l).left.appTop hq
  rw [map_mul, hmap, hmap, hmap, h₁, h₂, h₃] at h4
  exact Units.ext h4

end AlgebraicGeometry.FrameCocycle
