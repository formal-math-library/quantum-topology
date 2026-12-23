/-
Adjoints and changes of frame for families of linear maps differentiated along complexified
vectors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Identity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoints and changes of frame

The derivative of an adjoint along a complexified vector is the adjoint of the derivative along the
conjugate vector.  Covariant derivatives and curvatures change with a frame as expected.

## Main definitions

* `FurtherTheory.Faithful.conjVector`: the conjugate of a complexified vector.

## Main results

* `FurtherTheory.Faithful.cderiv_adjoint`: derivatives of adjoints.
* `FurtherTheory.Faithful.cderiv_add_comp_frame`: covariant derivatives in another frame.
* `FurtherTheory.Faithful.curvature_comp_frame`: curvatures in another frame.
-/

open Complex Filter Topology
open scoped ContDiff InnerProduct

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*} [NormedAddCommGroup X]

/-- The conjugate of a complexified vector. -/
def conjVector (ξ : X × X) : X × X :=
  (ξ.1, -ξ.2)

/-- Conjugation of complexified vectors is an involution. -/
@[simp]
theorem conjVector_conjVector (ξ : X × X) : conjVector (conjVector ξ) = ξ := by
  simp [conjVector]

variable [NormedSpace ℝ X]

section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable (V W) in
/-- The adjoint as a real linear map. -/
def adjointReal : (V →L[ℂ] W) →L[ℝ] (W →L[ℂ] V) :=
  AddMonoidHom.toRealLinearMap (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := V) (F := W)).toAddEquiv
    ContinuousLinearMap.adjoint.continuous

/-- The values of the adjoint as a real linear map. -/
theorem adjointReal_apply (f : V →L[ℂ] W) : adjointReal V W f = f† :=
  rfl

variable {x : X} {ξ : X × X} {f : X → V →L[ℂ] W}

/-- The adjoints of a smooth family are a smooth family. -/
theorem contDiffAt_adjoint (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => (f y)†) x :=
  (adjointReal V W).contDiff.contDiffAt.comp x hf

/-- **The derivative of an adjoint** is the adjoint of the derivative along the conjugate vector. -/
theorem cderiv_adjoint (hf : DifferentiableAt ℝ f x) :
    cderiv ξ (fun y => (f y)†) x = (cderiv (conjVector ξ) f x)† := by
  have h : fderiv ℝ (fun y => (f y)†) x = (adjointReal V W).comp (fderiv ℝ f x) :=
    ((adjointReal V W).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [cderiv, h, conjVector, ContinuousLinearMap.comp_apply, adjointReal_apply, map_add,
    map_smulₛₗ, map_neg, conj_I, smul_neg, neg_smul, neg_neg]

end Adjoint

section Frame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {ξ η : X × X} {x : X}
  {r : X → V →L[ℂ] V}

/-- **Covariant derivatives in another frame.** -/
theorem cderiv_add_comp_frame {θ θ' : X → V →L[ℂ] W} {A A' : V →L[ℂ] V}
    (hr : DifferentiableAt ℝ r x) (hθ : DifferentiableAt ℝ θ' x)
    (h : ∀ᶠ y in 𝓝 x, θ' y ∘L r y = θ y) (hA : A' ∘L r x = cderiv ξ r x + r x ∘L A) :
    (cderiv ξ θ' x + θ' x ∘L A') ∘L r x = cderiv ξ θ x + θ x ∘L A := by
  rw [← cderiv_congr h, cderiv_comp hθ hr, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc, hA, ContinuousLinearMap.comp_add, ← h.self_of_nhds,
    ContinuousLinearMap.comp_assoc, add_assoc]

/-- **Curvatures in another frame.** -/
theorem curvature_comp_frame {A₁ A₂ A₁' A₂' : X → V →L[ℂ] V} (hr : ContDiffAt ℝ ∞ r x)
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hA₁' : DifferentiableAt ℝ A₁' x) (hA₂' : DifferentiableAt ℝ A₂' x)
    (h₁ : ∀ᶠ y in 𝓝 x, A₁' y ∘L r y = cderiv ξ r y + r y ∘L A₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, A₂' y ∘L r y = cderiv η r y + r y ∘L A₂ y) :
    curvature ξ η A₁' A₂' x ∘L r x = r x ∘L curvature ξ η A₁ A₂ x := by
  have hrd : DifferentiableAt ℝ r x := hr.differentiableAt (by simp)
  have d : ∀ ζ : X × X, DifferentiableAt ℝ (cderiv ζ r) x := fun ζ =>
    (contDiffAt_cderiv hr).differentiableAt (by simp)
  have dc : ∀ {A : X → V →L[ℂ] V}, DifferentiableAt ℝ A x →
      DifferentiableAt ℝ (fun y => r y ∘L A y) x := fun hA =>
    (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear
      hrd.hasFDerivAt hA.hasFDerivAt).differentiableAt
  have e₁ : cderiv η A₁' x ∘L r x + A₁' x ∘L cderiv η r x =
      cderiv η (cderiv ξ r) x + (cderiv η r x ∘L A₁ x + r x ∘L cderiv η A₁ x) := by
    rw [← cderiv_comp hA₁' hrd, cderiv_congr h₁, cderiv_add (d ξ) (dc hA₁), cderiv_comp hrd hA₁]
  have e₂ : cderiv ξ A₂' x ∘L r x + A₂' x ∘L cderiv ξ r x =
      cderiv η (cderiv ξ r) x + (cderiv ξ r x ∘L A₂ x + r x ∘L cderiv ξ A₂ x) := by
    rw [← cderiv_comp hA₂' hrd, cderiv_congr h₂, cderiv_add (d η) (dc hA₂), cderiv_comp hrd hA₂,
      cderiv_comm hr]
  have f₁ := h₁.self_of_nhds
  have f₂ := h₂.self_of_nhds
  unfold curvature
  have g₁ : (A₁' x ∘L A₂' x) ∘L r x = A₁' x ∘L cderiv η r x +
      (cderiv ξ r x + r x ∘L A₁ x) ∘L A₂ x := by
    rw [ContinuousLinearMap.comp_assoc, f₂, ContinuousLinearMap.comp_add, ← f₁]
    rfl
  have g₂ : (A₂' x ∘L A₁' x) ∘L r x = A₂' x ∘L cderiv ξ r x +
      (cderiv η r x + r x ∘L A₂ x) ∘L A₁ x := by
    rw [ContinuousLinearMap.comp_assoc, f₁, ContinuousLinearMap.comp_add, ← f₂]
    rfl
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp, g₁, g₂,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_assoc]
  rw [← sub_eq_iff_eq_add'.2 e₂.symm, ← sub_eq_iff_eq_add'.2 e₁.symm]
  abel

end Frame

end FurtherTheory.Faithful
