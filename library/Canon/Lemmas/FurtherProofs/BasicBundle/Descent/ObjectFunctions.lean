/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Equation
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Powers

/-!
# Functions that change by a cocycle, at all objects of a stack

Let `φ` be a function on the atlas of a stack that changes by a frame cocycle, and `φ'` a function
on the base of an object `y` that differs from `φ` by a unit on the product of `y` with the atlas.
Each function on the atlas that changes by a power of the cocycle then gives a function on the base
of `y`.

## Main definitions

* `AlgebraicGeometry.FrameCocycle.IsFunctionAt ha φ F m φ' F'`: the function `F'` on the base of an
  object corresponds to the function `F` on the atlas.

## Main results

* `AlgebraicGeometry.FrameCocycle.exists_isFunctionAt`: **functions descend.**
* `AlgebraicGeometry.FrameCocycle.IsFunctionAt.mul_pow_eq`: the functions at two objects.
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.FrameCocycle

open Functor.IsFiberedInGroupoids StatementNotions Scheme
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a y : Y}
  (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)

/-- The function `F'` on the base of `y` **corresponds** to the function `F` on the atlas, with
equations `φ'` and `φ` and in degree `m`: on the product of `y` with the atlas `φ'` is the multiple
of `φ` by a unit, and `F'` that of `F` by the power of this unit. -/
def IsFunctionAt (φ F : Γ((p.obj a).left, ⊤)) (m : ℕ) (φ' F' : Γ((p.obj y).left, ⊤)) : Prop :=
  ∃ b : Γ((p.obj (cover ha y)).left, ⊤)ˣ,
    (p.map (proj ha y)).left.appTop φ' = b.val * (p.map (frame ha y)).left.appTop φ ∧
    (p.map (proj ha y)).left.appTop F' = b.val ^ m * (p.map (frame ha y)).left.appTop F

/-- The inverse image of a function along a composite. -/
theorem appTop_map_comp {x y z : Y} (f : x ⟶ y) (g : y ⟶ z) (r : Γ((p.obj z).left, ⊤)) :
    (p.map (f ≫ g)).left.appTop r = (p.map f).left.appTop ((p.map g).left.appTop r) := by
  rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

variable {ha} {φ F : Γ((p.obj a).left, ⊤)} {m : ℕ}

/-- **The functions at two objects**, on an object that maps to both. -/
theorem IsFunctionAt.mul_pow_eq {y' z : Y} {φ₁ F₁ : Γ((p.obj y).left, ⊤)}
    {φ₂ F₂ : Γ((p.obj y').left, ⊤)} (h₁ : IsFunctionAt ha φ F m φ₁ F₁)
    (h₂ : IsFunctionAt ha φ F m φ₂ F₂) (g₁ : z ⟶ y) (g₂ : z ⟶ y') :
    (p.map g₁).left.appTop F₁ * (p.map g₂).left.appTop φ₂ ^ m =
      (p.map g₂).left.appTop F₂ * (p.map g₁).left.appTop φ₁ ^ m := by
  obtain ⟨b₁, hφ₁, hF₁⟩ := h₁
  obtain ⟨b₂, hφ₂, hF₂⟩ := h₂
  have hinj : Function.Injective (p.map (proj ha z)).left.appTop :=
    Scheme.app_injective _ ⊤
  have key {x : Y} (g : z ⟶ x) (r : Γ((p.obj x).left, ⊤)) :
      (p.map (proj ha z)).left.appTop ((p.map g).left.appTop r) =
        (p.map (coverMap ha g)).left.appTop ((p.map (proj ha x)).left.appTop r) := by
    rw [← appTop_map_comp, ← appTop_map_comp, coverMap_proj]
  have key' {x : Y} (g : z ⟶ x) (r : Γ((p.obj a).left, ⊤)) :
      (p.map (coverMap ha g)).left.appTop ((p.map (frame ha x)).left.appTop r) =
        (p.map (frame ha z)).left.appTop r := by
    rw [← appTop_map_comp, coverMap_frame]
  refine hinj ?_
  simp only [map_mul, map_pow, key, hφ₁, hF₁, hφ₂, hF₂, key']
  ring

/-- The function on the atlas corresponds to itself. -/
theorem isFunctionAt_self {c : FrameCocycle p a} (hφ : φ ∈ c.functions)
    (hF : F ∈ (c ^ m).functions) : IsFunctionAt ha φ F m φ F :=
  ⟨c.unit (proj ha a) (frame ha a), hφ _ _, (c.mem_functions_pow_iff).1 hF _ _⟩

variable [p.IsFiberedInGroupoids]

/-- Functions on the base of an object descend along a flat surjection of finite presentation. -/
theorem exists_appTop_eq {x : Y} (s : x ⟶ y) [Flat (p.map s).left] [Surjective (p.map s).left]
    [LocallyOfFinitePresentation (p.map s).left] {r : Γ((p.obj x).left, ⊤)}
    (h : ∀ {z : Y} (k k' : z ⟶ x), k ≫ s = k' ≫ s →
      (p.map k).left.appTop r = (p.map k').left.appTop r) :
    ∃ r' : Γ((p.obj y).left, ⊤), (p.map s).left.appTop r' = r := by
  refine (existsUnique_app_eq (p.map s).left (U := ⊤) (a := r)
    fun {T} t t' htt' ht ht' => ?_).exists
  obtain ⟨z, ε, hε, k, k', hkk', hk, hk'⟩ := exists_lifts s t t' htt'
  have : IsIso ε.appTop := inferInstanceAs (IsIso (Scheme.Γ.map ε.op))
  refine (ConcreteCategory.bijective_of_isIso ε.appTop).1 ?_
  have key {t : T ⟶ (p.obj x).left} {k : z ⟶ x} (hk : (p.map k).left = ε ≫ t)
      (ht : ⊤ ≤ t ⁻¹ᵁ ⊤) : ε.appTop (t.value ht r) = (p.map k).left.appTop r :=
    (appTop_value ε t ht r).trans ((value_congr hk.symm _ le_rfl r).trans (value_top _ _ r))
  exact (key hk ht).trans ((h k k' hkk').trans (key hk' ht').symm)

/-- **Functions descend**: each function on the atlas that changes by a power of the cocycle has a
corresponding function at an object, if the equation there is regular. -/
theorem exists_isFunctionAt {c : FrameCocycle p a} (hφ : φ ∈ c.functions)
    (hF : F ∈ (c ^ m).functions) {φ' : Γ((p.obj y).left, ⊤)} (hφ' : IsRegularFunction φ')
    {b : Γ((p.obj (cover ha y)).left, ⊤)ˣ}
    (hb : (p.map (proj ha y)).left.appTop φ' = b.val * (p.map (frame ha y)).left.appTop φ) :
    ∃ F', IsFunctionAt ha φ F m φ' F' := by
  have key {z : Y} (k k' : z ⟶ cover ha y) (h : k ≫ proj ha y = k' ≫ proj ha y) :
      (p.map k).left.appTop b.val * c.unit (k ≫ frame ha y) (k' ≫ frame ha y) =
        (p.map k').left.appTop b.val := by
    let κ' := proj ha (cover ha y)
    let κ := coverLift ha (frame ha (cover ha y)) (κ' ≫ proj ha y)
    have hκ : κ ≫ proj ha y = κ' ≫ proj ha y := coverLift_proj _ _ _
    have hreg : IsRegularFunction ((p.map (κ' ≫ proj ha y)).left.appTop φ') := by
      have : Smooth (p.map (κ' ≫ proj ha y)).left := by
        rw [p.map_comp, Over.comp_left]
        infer_instance
      exact hφ'.appTop _
    have h1 (q : cover ha (cover ha y) ⟶ cover ha y) : (p.map (q ≫ proj ha y)).left.appTop φ' =
        (p.map q).left.appTop b.val * (p.map (q ≫ frame ha y)).left.appTop φ := by
      rw [appTop_map_comp, hb, map_mul, ← appTop_map_comp]
    have h2 : (p.map κ).left.appTop b.val * c.unit (κ ≫ frame ha y) (κ' ≫ frame ha y) =
        (p.map κ').left.appTop b.val := by
      refine hreg.eq_of_mul_eq ?_
      have h3 := (h1 κ).symm.trans ((congrArg (fun q => (p.map q).left.appTop φ') hκ).trans (h1 κ'))
      rw [hφ (κ ≫ frame ha y) (κ' ≫ frame ha y)] at h3
      rw [h1 κ']
      linear_combination (p.map κ').left.appTop b.val * h3
    let l := coverLift ha (k ≫ frame ha y) k'
    have hl' : l ≫ κ' = k' := coverLift_proj _ _ _
    have hl : l ≫ κ = k := hom_ext_cover ha (by simp [κ, l]) (by
      rw [Category.assoc, hκ, ← Category.assoc, hl', h])
    have h4 := congrArg (p.map l).left.appTop h2
    rw [map_mul, map_unit, ← appTop_map_comp, ← appTop_map_comp, ← Category.assoc,
      ← Category.assoc, hl, hl'] at h4
    exact h4
  obtain ⟨F', hF'⟩ := exists_appTop_eq (proj ha y)
    (r := b.val ^ m * (p.map (frame ha y)).left.appTop F) fun {z} k k' h => by
      rw [map_mul, map_mul, map_pow, map_pow, ← appTop_map_comp, ← appTop_map_comp, ← key k k' h,
        (c.mem_functions_pow_iff).1 hF (k ≫ frame ha y) (k' ≫ frame ha y)]
      ring
  exact ⟨F', b, hb, hF'⟩

end AlgebraicGeometry.FrameCocycle
