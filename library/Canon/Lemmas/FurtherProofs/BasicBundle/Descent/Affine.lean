/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Line
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Twisted

/-!
# Functions that change by a cocycle on affine open sets

For a flat map the functions on an affine open set that change by a unit cocycle have no common
zero.

## Main results

* `AlgebraicGeometry.Scheme.UnitCocycle.span_eq_top`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S T X Z : Scheme.{u}} {m : Z ⟶ S}

/-- A point in an affine open set is given by the values of functions. -/
theorem toSpecΓ_map_value_fromSpec {W : Z.Opens} (hW : IsAffineOpen W) (x : T ⟶ Z)
    (hx : ⊤ ≤ x ⁻¹ᵁ W) :
    T.toSpecΓ ≫ Spec.map (x.appLE W ⊤ hx) ≫ hW.fromSpec = x := by
  obtain ⟨x', hx'⟩ := exists_comp_ι hx
  have h : x.appLE W ⊤ hx = W.topIso.inv ≫ x'.appTop := by
    ext f
    exact ((value_topIso_inv x' f).trans (value_congr hx' _ hx f)).symm
  rw [h, Spec.map_comp_assoc, ← toSpecΓ_naturality_assoc, ← hx', ← hW.toSpecΓ_fromSpec]
  rfl

namespace UnitCocycle

variable (c : UnitCocycle m)

/-- On an affine open set the functions that change by the cocycle have no common zero. -/
theorem span_eq_top [Flat m] {V : S.Opens} {W : Z.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hWV : W ≤ m ⁻¹ᵁ V) :
    Ideal.span {e : Γ(Z, W) | ∀ {T : Scheme.{u}} (x y : T ⟶ Z) (h : x ≫ m = y ≫ m)
      (hx : ⊤ ≤ x ⁻¹ᵁ W) (hy : ⊤ ≤ y ⁻¹ᵁ W), x.value hx e = c.unit x y h * y.value hy e} = ⊤ := by
  let φ := m.appLE V W hWV
  let := φ.hom.toAlgebra
  have : Module.Flat Γ(S, V) Γ(Z, W) := m.flat_appLE hV hW hWV
  let pt {B : CommRingCat.{u}} (σ : Γ(Z, W) ⟶ B) : Spec B ⟶ Z := Spec.map σ ≫ hW.fromSpec
  have hpt {B : CommRingCat.{u}} (σ τ : Γ(Z, W) ⟶ B) (h : φ ≫ σ = φ ≫ τ) :
      pt σ ≫ m = pt τ ≫ m := by
    simp only [pt, Category.assoc, ← hV.SpecMap_appLE_fromSpec m hW hWV, ← Spec.map_comp_assoc]
    congr 2
  let C {B : CommRingCat.{u}} (σ τ : Γ(Z, W) ⟶ B) (h : φ ≫ σ = φ ≫ τ) : B :=
    (ΓSpecIso B).hom (c.unit (pt σ) (pt τ) (hpt σ τ h)).val
  have hC {B B' : CommRingCat.{u}} (ψ : B ⟶ B') (σ τ : Γ(Z, W) ⟶ B) (h : φ ≫ σ = φ ≫ τ) :
      ψ (C σ τ h) = C (σ ≫ ψ) (τ ≫ ψ) (by rw [← Category.assoc, h, Category.assoc]) := by
    have h1 := c.map_unit (Spec.map ψ) (pt σ) (pt τ) (hpt σ τ h)
    have h2 := ConcreteCategory.congr_hom (ΓSpecIso_naturality ψ)
      (c.unit (pt σ) (pt τ) (hpt σ τ h)).val
    refine h2.symm.trans (congrArg (ΓSpecIso B').hom (h1.trans ?_))
    congr! 2 <;> simp [pt]
  have hmul {B : CommRingCat.{u}} (σ τ υ : Γ(Z, W) ⟶ B) (h : φ ≫ σ = φ ≫ τ)
      (h' : φ ≫ τ = φ ≫ υ) : C σ τ h * C τ υ h' = C σ υ (h.trans h') := by
    rw [← map_mul, ← Units.val_mul, c.mul_unit]
  have hcongr {B : CommRingCat.{u}} {σ σ' τ τ' : Γ(Z, W) ⟶ B} (e : σ = σ') (e' : τ = τ')
      (h : φ ≫ σ = φ ≫ τ) (h' : φ ≫ σ' = φ ≫ τ') : C σ τ h = C σ' τ' h' := by
    subst e e'
    rfl
  let i₁ : Γ(Z, W) ⟶ .of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let i₂ : Γ(Z, W) ⟶ .of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hi : φ ≫ i₁ = φ ≫ i₂ := by
    ext r
    exact (Algebra.TensorProduct.includeLeft (R := Γ(S, V)) (S := Γ(S, V)) (A := Γ(Z, W))
      (B := Γ(Z, W))).commutes r |>.trans (Algebra.TensorProduct.includeRight.commutes r).symm
  have hunit : IsUnit (C i₁ i₂ hi) := (c.unit _ _ _).isUnit.map (ΓSpecIso _).hom.hom
  refine top_unique ((Algebra.TensorProduct.span_twisted_eq_top hunit ?_).ge.trans
    (Ideal.span_mono fun a ha T x y h hx hy => ?_))
  · let ψ₁ : CommRingCat.of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⟶
        .of ((Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⊗[Γ(S, V)] Γ(Z, W)) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    let ψ₂ : CommRingCat.of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⟶
        .of ((Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⊗[Γ(S, V)] Γ(Z, W)) :=
      CommRingCat.ofHom (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
        (AlgHom.id Γ(S, V) Γ(Z, W))).toRingHom
    let ψ₃ : CommRingCat.of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⟶
        .of ((Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⊗[Γ(S, V)] Γ(Z, W)) :=
      CommRingCat.ofHom (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeLeft (S := Γ(S, V))) (AlgHom.id Γ(S, V) Γ(Z, W))).toRingHom
    have e₁ : i₂ ≫ ψ₁ = i₁ ≫ ψ₂ := by ext a; simp [i₁, i₂, ψ₁, ψ₂]
    have e₂ : i₁ ≫ ψ₁ = i₁ ≫ ψ₃ := by ext a; simp [i₁, ψ₁, ψ₃]
    have e₃ : i₂ ≫ ψ₂ = i₂ ≫ ψ₃ := by ext a; simp [i₂, ψ₂, ψ₃]
    refine (congrArg₂ (· * ·) (hC ψ₁ i₁ i₂ hi) (hC ψ₂ i₁ i₂ hi)).trans
      (Eq.trans ?_ (hC ψ₃ i₁ i₂ hi).symm)
    have hψ (ψ : CommRingCat.of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⟶
        .of ((Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⊗[Γ(S, V)] Γ(Z, W))) : φ ≫ i₁ ≫ ψ = φ ≫ i₂ ≫ ψ := by
      rw [← Category.assoc, hi, Category.assoc]
    have h₂ : φ ≫ i₂ ≫ ψ₁ = φ ≫ i₂ ≫ ψ₂ := by rw [e₁, hψ]
    exact (congrArg (C (i₁ ≫ ψ₁) (i₂ ≫ ψ₁) (hψ ψ₁) * ·) (hcongr e₁.symm rfl (hψ ψ₂) h₂)).trans
      ((hmul _ _ _ (hψ ψ₁) h₂).trans (hcongr e₂ e₃ ((hψ ψ₁).trans h₂) (hψ ψ₃)))
  · let σ := x.appLE W ⊤ hx
    let τ := y.appLE W ⊤ hy
    have hστ : φ ≫ σ = φ ≫ τ := by
      rw [Hom.appLE_comp_appLE, Hom.appLE_comp_appLE]
      congr 1
    let ψ : CommRingCat.of (Γ(Z, W) ⊗[Γ(S, V)] Γ(Z, W)) ⟶ Γ(T, ⊤) :=
      letI := (φ ≫ σ).hom.toAlgebra
      CommRingCat.ofHom (Algebra.TensorProduct.lift (S := Γ(S, V))
        { σ.hom with commutes' := fun _ => rfl }
        { τ.hom with commutes' := fun r => (ConcreteCategory.congr_hom hστ r).symm }
        fun _ _ => .all _ _).toRingHom
    have hψ₁ : i₁ ≫ ψ = σ := by ext a; simp [i₁, ψ]
    have hψ₂ : i₂ ≫ ψ = τ := by ext a; simp [i₂, ψ]
    have hval : C σ τ hστ = c.unit x y h := by
      have h1 := c.map_unit T.toSpecΓ (pt σ) (pt τ) (hpt σ τ hστ)
      rw [toSpecΓ_appTop] at h1
      refine h1.trans ?_
      congr! 2 <;> exact toSpecΓ_map_value_fromSpec hW _ _
    have h1 := congrArg ψ ha
    rw [map_mul] at h1
    refine (ConcreteCategory.congr_hom hψ₁ a).symm.trans (h1.trans ?_)
    refine congrArg₂ (· * ·) ((hC ψ i₁ i₂ hi).trans ?_) (ConcreteCategory.congr_hom hψ₂ a)
    exact (hcongr hψ₁ hψ₂ (by rw [hψ₁, hψ₂, hστ]) hστ).trans hval

end UnitCocycle

end AlgebraicGeometry.Scheme
