/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Sections

/-!
# Powers of the line bundle of a frame cocycle

The sections of the powers of the line bundle of a frame cocycle are the functions on the atlas
that change by the powers of the cocycle, and a line bundle with a frame that changes by the
inverse of a power is inverse to this power.

## Main definitions

* `AlgebraicGeometry.FrameCocycle.functions c`: the functions that change by the cocycle.
* `AlgebraicGeometry.FrameCocycle.sectionsEquiv`: sections of powers are functions on the atlas.

## Main results

* `AlgebraicGeometry.FrameCocycle.IsFrame.bijective_function`: **sections from frames.**
* `AlgebraicGeometry.FrameCocycle.nonempty_iso_const`: **inverse line bundles.**
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.FrameCocycle

open StatementNotions
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}
  (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a) (c : FrameCocycle p a)

/-- The unit of two equal maps. -/
theorem unit_self {z : Y} (f : z ⟶ a) : c.unit f f = 1 :=
  mul_eq_left.1 (c.mul_unit f f f)

/-- The unit of the maps in the other order. -/
theorem unit_symm {z : Y} (f g : z ⟶ a) : c.unit g f = (c.unit f g)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((c.mul_unit g f g).trans (c.unit_self g))

/-- The functions on the atlas that change by the cocycle. -/
def functions : AddSubgroup Γ((p.obj a).left, ⊤) where
  carrier := {F | ∀ {z : Y} (f g : z ⟶ a),
    (p.map f).left.appTop F = c.unit f g * (p.map g).left.appTop F}
  zero_mem' f g := by rw [map_zero, map_zero, mul_zero]
  add_mem' hF hG _ f g := by rw [map_add, map_add, mul_add, hF, hG]
  neg_mem' hF _ f g := by rw [map_neg, map_neg, mul_neg, hF]

namespace IsFrame

variable {c} {L : StackModule p} {e : Γ(L.obj a, ⊤)} (h : c.IsFrame L e) (hL : L.IsLineBundle)

include h hL

/-- The multiple of a frame by a function has the same inverse images along any two maps exactly if
the function changes by the cocycle. -/
theorem mem_functions_iff {F : Γ((p.obj a).left, ⊤)} : F ∈ c.functions ↔
    ∀ {z : Y} (f g : z ⟶ a), restrictSection L f (F • e) = restrictSection L g (F • e) := by
  have key {z : Y} (f g : z ⟶ a) : restrictSection L f (F • e) = restrictSection L g (F • e) ↔
      (p.map f).left.appTop F = c.unit f g * (p.map g).left.appTop F := by
    rw [restrictSection_smul, restrictSection_smul, h.restrict_eq f g, smul_smul, mul_comm]
    exact ⟨(isGenerator_restrictSection hL f h.isGenerator).smul_injective, congrArg (· • _)⟩
  exact ⟨fun hF z f g => (key f g).2 (hF f g), fun hF z f g => (key f g).1 (hF f g)⟩

/-- A section of a line bundle with a frame has one coordinate on the atlas. -/
theorem existsUnique_function (σ : L.sections) : ∃! F : c.functions, F.1 • e = σ.1 a := by
  obtain ⟨F, hF⟩ := (h.isGenerator ⊤ le_rfl).2 (σ.1 a)
  simp only [res_self] at hF
  refine ⟨⟨F, (h.mem_functions_iff hL).2 fun f g => ?_⟩, hF, fun F' hF' => Subtype.ext
    (h.isGenerator.smul_injective (hF'.trans hF.symm))⟩
  rw [hF, StackModule.mem_sections_iff.1 σ.2, StackModule.mem_sections_iff.1 σ.2]

/-- The coordinate of a section in the frame, a function on the atlas. -/
def function : L.sections →+ c.functions :=
  AddMonoidHom.mk' (fun σ => (h.existsUnique_function hL σ).choose) fun σ τ =>
    ((h.existsUnique_function hL (σ + τ)).choose_spec.2 _ (by
      refine (add_smul _ _ _).trans ?_
      exact congrArg₂ (· + ·) (h.existsUnique_function hL σ).choose_spec.1
        (h.existsUnique_function hL τ).choose_spec.1)).symm

/-- A section is the multiple of the frame by its coordinate. -/
theorem function_smul (σ : L.sections) : (h.function hL σ).1 • e = σ.1 a :=
  (h.existsUnique_function hL σ).choose_spec.1

/-- The coordinate of a multiple. -/
theorem function_smul_right (r : Γ(B, ⊤)) (σ : L.sections) :
    (h.function hL (r • σ)).1 = (p.obj a).hom.appTop r * (h.function hL σ).1 := by
  refine h.isGenerator.smul_injective ((h.function_smul hL _).trans ?_)
  rw [mul_smul, h.function_smul]
  rfl

end IsFrame

/-- The functions that change by a power of the cocycle. -/
theorem mem_functions_pow_iff {m : ℕ} {F : Γ((p.obj a).left, ⊤)} : F ∈ (c ^ m).functions ↔
    ∀ {z : Y} (f g : z ⟶ a),
      (p.map f).left.appTop F = (c.unit f g).val ^ m * (p.map g).left.appTop F := by
  refine forall_congr' fun z => forall_congr' fun f => forall_congr' fun g => ?_
  rw [pow_unit_apply, Units.val_pow_eq_pow_val]

variable [p.IsFiberedInGroupoids]

include ha in
/-- **The sections of a line bundle with a frame are the functions on the atlas that change by the
cocycle.** -/
theorem IsFrame.bijective_function {c : FrameCocycle p a} {L : StackModule p} {e : Γ(L.obj a, ⊤)}
    (h : c.IsFrame L e) (hL : L.IsLineBundle) : Function.Bijective (h.function hL) := by
  refine ⟨fun σ τ hστ => Subtype.ext ?_, fun F => ?_⟩
  · have hx {z : Y} (f g : z ⟶ a) : restrictSection L f (σ.1 a) = restrictSection L g (σ.1 a) := by
      rw [StackModule.mem_sections_iff.1 σ.2, StackModule.mem_sections_iff.1 σ.2]
    refine (StackModule.existsUnique_mem_sections hL ha h.isGenerator hx).unique ⟨σ.2, rfl⟩
      ⟨τ.2, ?_⟩
    rw [← h.function_smul hL, ← h.function_smul hL, hστ]
  · obtain ⟨σ, ⟨hσ, hσ'⟩, -⟩ := StackModule.existsUnique_mem_sections hL ha h.isGenerator
      ((h.mem_functions_iff hL).1 F.2)
    exact ⟨⟨σ, hσ⟩, Subtype.ext (h.isGenerator.smul_injective ((h.function_smul hL _).trans hσ'))⟩

/-- **A line bundle with a frame that changes by the power of the cocycle in the other direction is
inverse to the power of the line bundle of the cocycle.** -/
theorem nonempty_iso_const {D : StackModule p} (hD : D.IsLineBundle) {e : Γ(D.obj a, ⊤)}
    (he : IsGenerator (D.obj a) e) {m : ℕ} (h : ∀ {z : Y} (f g : z ⟶ a),
      restrictSection D f e = (c.unit f g ^ m).val • restrictSection D g e) :
    Nonempty (((c.line ha).tensorPow m).tensor D ≅
      StackModule.const p (structureModule B)) := by
  have hD' : ((c ^ m)⁻¹).IsFrame D e := ⟨he, fun f g => by
    rw [h g f, c.unit_symm f g, inv_pow, ← pow_unit_apply]
    rfl⟩
  have h1 := ((c.isFrame_lineFrame ha).pow m).tensor hD'
  rw [mul_inv_cancel] at h1
  obtain ⟨φ, -⟩ := h1.exists_iso ha (((c.isLineBundle_line ha).tensorPow m).tensor hD)
    (isFrame_const p a) ((c.isLineBundle_line ha).tensorPow 0)
  exact ⟨φ⟩

/-- **The sections of the powers of the line bundle of a cocycle** are the functions on the atlas
that change by the powers of the cocycle. -/
def sectionsEquiv (m : ℕ) : ((c.line ha).tensorPow m).sections ≃+ (c ^ m).functions :=
  AddEquiv.ofBijective _ (((c.isFrame_lineFrame ha).pow m).bijective_function ha
    ((c.isLineBundle_line ha).tensorPow m))

/-- The function of a multiple of a section. -/
theorem sectionsEquiv_smul (m : ℕ) (r : Γ(B, ⊤)) (σ : ((c.line ha).tensorPow m).sections) :
    (c.sectionsEquiv ha m (r • σ)).1 = (p.obj a).hom.appTop r * (c.sectionsEquiv ha m σ).1 :=
  ((c.isFrame_lineFrame ha).pow m).function_smul_right ((c.isLineBundle_line ha).tensorPow m) r σ

/-- A section is zero at an object over the atlas exactly if its function is zero there. -/
theorem apply_eq_zero_iff (m : ℕ) {z : Y} (f : z ⟶ a) (σ : ((c.line ha).tensorPow m).sections) :
    σ.1 z = 0 ↔ (p.map f).left.appTop (c.sectionsEquiv ha m σ).1 = 0 := by
  have hL := (c.isLineBundle_line ha).tensorPow m
  have h := (c.isFrame_lineFrame ha).pow m
  rw [← StackModule.mem_sections_iff.1 σ.2 f, ← h.function_smul hL σ, restrictSection_smul]
  exact ⟨fun h0 => (isGenerator_restrictSection hL f h.isGenerator).smul_injective
    (h0.trans (zero_smul _ _).symm), fun h0 => (congrArg (· • _) h0).trans (zero_smul _ _)⟩

end AlgebraicGeometry.FrameCocycle
