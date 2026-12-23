/-
The covector of a connection form along a map to a complex vector space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RankOne
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The covector of a connection form

Sections of a Hermitian line bundle with connection are functions on its circle bundle.  Let `m`
holomorphic sections be coordinates of the cone over the circle bundle.  The connection form `ϑ`
is then `√-1` times the pullback of a complex linear form `b` with value one at the coordinates
themselves.  The derivative of `b` is given by the curvature.

## Main definitions and results

* `FurtherTheory.Faithful.IsContactFrame`
* `FurtherTheory.Faithful.contactCovector`
* `FurtherTheory.Faithful.IsContactFrame.dotProduct_contactCovector`
* `FurtherTheory.Faithful.fderiv_covector_sub`
-/

open Filter Topology Module Matrix
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The differential of the positive multiples of the values of a map with value `z` and
differential `L`. -/
def coneLinear (z : Fin m → ℂ) (L : E →L[ℝ] Fin m → ℂ) : ℝ × E →L[ℝ] Fin m → ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight z + L.comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem coneLinear_apply (z : Fin m → ℂ) (L : E →L[ℝ] Fin m → ℂ) (q : ℝ × E) :
    coneLinear z L q = q.1 • z + L q.2 := rfl

/-- At a point with the value `z` and the differential `L` the map is a coordinate system of the
cone, in which the multiplication by `√-1` is that of the sections of a line bundle with the
connection form `ϑ`. -/
structure IsContactFrame (z : Fin m → ℂ) (L : E →L[ℝ] Fin m → ℂ) (ϑ : E →L[ℝ] ℝ) : Prop where
  exists_equiv : ∃ e : (ℝ × E) ≃L[ℝ] (Fin m → ℂ), (e : ℝ × E →L[ℝ] Fin m → ℂ) = coneLinear z L
  exists_rotated : ∀ (r : ℝ) (v : E), ∃ v', ϑ v' = -r ∧
    ϑ v • z + L v' = Complex.I • (r • z + L v)

/-- The complex linear form with value `t - √-1 ϑ v` at `t • z + L v`. -/
def contactCovector (z : Fin m → ℂ) (L : E →L[ℝ] Fin m → ℂ) (ϑ : E →L[ℝ] ℝ) (a : Fin m) : ℂ :=
  ((coneLinear z L).inverse (Pi.single a 1)).1 -
    ϑ ((coneLinear z L).inverse (Pi.single a 1)).2 * Complex.I

namespace IsContactFrame

variable {z : Fin m → ℂ} {L : E →L[ℝ] Fin m → ℂ} {ϑ : E →L[ℝ] ℝ} (h : IsContactFrame z L ϑ)
include h

/-- The characteristic property of the covector. -/
theorem dotProduct_contactCovector (t : ℝ) (v : E) :
    contactCovector z L ϑ ⬝ᵥ (t • z + L v) = t - ϑ v * Complex.I := by
  obtain ⟨e, he⟩ := h.exists_equiv
  let ℓ : (Fin m → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun ζ => (e.symm ζ).1 - ϑ (e.symm ζ).2 * Complex.I
      map_add' := fun ζ ζ' => by simp; ring
      map_smul' := fun c ζ => by simp; ring }
  have he' : ∀ (t : ℝ) v, e (t, v) = t • z + L v := fun t v =>
    congrArg (fun A : ℝ × E →L[ℝ] Fin m → ℂ => A (t, v)) he
  have hℓ : ∀ (t : ℝ) v, ℓ (t • z + L v) = t - ϑ v * Complex.I := fun t v => by
    change ((e.symm _).1 : ℂ) - ϑ (e.symm _).2 * Complex.I = _
    rw [← he', e.symm_apply_apply]
  have hI : ∀ ζ, ℓ (Complex.I • ζ) = Complex.I * ℓ ζ := fun ζ => by
    obtain ⟨⟨r, v⟩, rfl⟩ := e.surjective ζ
    obtain ⟨v', h1, h2⟩ := h.exists_rotated r v
    rw [he', ← h2, hℓ, hℓ, h1]
    push_cast
    linear_combination (ϑ v : ℂ) * Complex.I_sq
  have hc : ∀ (c : ℂ) ζ, ℓ (c • ζ) = c * ℓ ζ := fun c ζ => by
    have h1 : c • ζ = c.re • ζ + c.im • (Complex.I • ζ) := by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
      rfl
    rw [h1, map_add, map_smul, map_smul, hI]
    conv_rhs => rw [← Complex.re_add_im c]
    simp only [Complex.real_smul]
    ring
  rw [← hℓ]
  have hs : ∀ ζ : Fin m → ℂ, ζ = ∑ a, ζ a • Pi.single a (1 : ℂ) := fun ζ => by
    simpa using (pi_eq_sum_univ' ζ)
  have hb : ∀ a, contactCovector z L ϑ a = ℓ (Pi.single a 1) := fun a => by
    rw [contactCovector, ← he, ContinuousLinearMap.inverse_equiv]
    rfl
  conv_rhs => rw [hs (t • z + L v)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hc, hb, mul_comm]

/-- The covector has the value one at the coordinates. -/
theorem dotProduct_self : contactCovector z L ϑ ⬝ᵥ z = 1 := by
  simpa using h.dotProduct_contactCovector 1 0

/-- The connection form in terms of the covector. -/
theorem dotProduct_apply (v : E) : contactCovector z L ϑ ⬝ᵥ L v = -(ϑ v * Complex.I) := by
  simpa using h.dotProduct_contactCovector 0 v

/-- A complex linear form that vanishes at the coordinates and on their derivatives is zero. -/
theorem eq_zero {β : Fin m → ℂ} (h0 : β ⬝ᵥ z = 0) (hv : ∀ v, β ⬝ᵥ L v = 0) : β = 0 := by
  obtain ⟨e, he⟩ := h.exists_equiv
  refine dotProduct_eq_zero_iff.1 fun ζ => ?_
  obtain ⟨⟨t, v⟩, rfl⟩ := e.surjective ζ
  rw [show e (t, v) = t • z + L v from congrArg (fun A : ℝ × E →L[ℝ] Fin m → ℂ => A (t, v)) he,
    dotProduct_add, hv, dotProduct_smul, h0, smul_zero, add_zero]

/-- The covector is determined by its values. -/
theorem eq_contactCovector {β : Fin m → ℂ} (h0 : β ⬝ᵥ z = 1)
    (hv : ∀ v, β ⬝ᵥ L v = -(ϑ v * Complex.I)) : β = contactCovector z L ϑ :=
  sub_eq_zero.1 (h.eq_zero (by rw [sub_dotProduct, h0, h.dotProduct_self, sub_self]) fun v => by
    rw [sub_dotProduct, hv, h.dotProduct_apply, sub_self])

end IsContactFrame

section Smooth

variable [CompleteSpace E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}
  {z : X → Fin m → ℂ} {L : X → E →L[ℝ] Fin m → ℂ} {ϑ : X → E →L[ℝ] ℝ}

/-- The covector depends smoothly on the data. -/
theorem contDiffAt_contactCovector (hz : ContDiffAt ℝ ∞ z x₀) (hL : ContDiffAt ℝ ∞ L x₀)
    (hϑ : ContDiffAt ℝ ∞ ϑ x₀) (h : IsContactFrame (z x₀) (L x₀) (ϑ x₀)) :
    ContDiffAt ℝ ∞ (fun x => contactCovector (z x) (L x) (ϑ x)) x₀ := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have h1 : ContDiffAt ℝ ∞ (fun x => coneLinear (z x) (L x)) x₀ :=
    (contDiffAt_const.smulRight hz).add (hL.clm_comp contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun x => (coneLinear (z x) (L x)).inverse) x₀ :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) x₀ (he ▸ contDiffAt_map_inverse e) h1
  refine contDiffAt_pi.2 fun a => ?_
  have h3 : ContDiffAt ℝ ∞ (fun x => (coneLinear (z x) (L x)).inverse (Pi.single a 1)) x₀ :=
    h2.clm_apply contDiffAt_const
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ h3.fst).sub
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ (hϑ.clm_apply h3.snd)).mul contDiffAt_const)

end Smooth

section Derivative

variable {f b : E → Fin m → ℂ} {ϑ : E → E →L[ℝ] ℝ} {x : E}

/-- The derivative of a covector with value one at the coordinates. -/
theorem fderiv_covector_dotProduct_self (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x)
    (h1 : ∀ᶠ y in 𝓝 x, b y ⬝ᵥ f y = 1) (hx : ∀ v, b x ⬝ᵥ fderiv ℝ f x v = -(ϑ x v * Complex.I))
    (v : E) : fderiv ℝ b x v ⬝ᵥ f x = ϑ x v * Complex.I := by
  have h2 := fderiv_dotProduct hb hf v
  rw [(show (fun x => b x ⬝ᵥ f x) =ᶠ[𝓝 x] fun _ => 1 from h1).fderiv_eq, hx] at h2
  simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply] at h2
  linear_combination -h2

/-- **The derivative of the covector of a connection form** in terms of the curvature. -/
theorem fderiv_covector_sub (hb : DifferentiableAt ℝ b x) (hf : ContDiffAt ℝ ∞ f x)
    (hϑ : DifferentiableAt ℝ ϑ x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, b y ⬝ᵥ fderiv ℝ f y v = -(ϑ y v * Complex.I)) (v w : E) :
    fderiv ℝ b x v ⬝ᵥ fderiv ℝ f x w - fderiv ℝ b x w ⬝ᵥ fderiv ℝ f x v =
      -((fderiv ℝ ϑ x v w - fderiv ℝ ϑ x w v : ℝ) * Complex.I) := by
  have key : ∀ v w, fderiv ℝ (fun y => b y ⬝ᵥ fderiv ℝ f y w) x v =
      -((fderiv ℝ ϑ x v w : ℝ) * Complex.I) := fun v w => by
    have h1 : HasFDerivAt (fun y => ϑ y w) ((fderiv ℝ ϑ x).flip w) x := by
      simpa using hϑ.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h2 : HasFDerivAt (fun y => -((ϑ y w : ℂ) * Complex.I))
        (-((Complex.ofRealCLM.comp ((fderiv ℝ ϑ x).flip w)).smulRight Complex.I)) x :=
      ((Complex.ofRealCLM.hasFDerivAt.comp x h1).mul_const' Complex.I).neg
    rw [(show (fun y => b y ⬝ᵥ fderiv ℝ f y w) =ᶠ[𝓝 x] fun y => -(ϑ y w * Complex.I) from
      h.mono fun y hy => hy w).fderiv_eq, h2.fderiv]
    rfl
  rw [← fderiv_dotProduct_fderiv hb hf, key, key]
  push_cast
  ring

/-- The part of type `(0, 1)` of the covariant derivative of the covector. -/
def covectorDbar (b : E → Fin m → ℂ) (ϑ : E → E →L[ℝ] ℝ) (x v v' : E) : Fin m → ℂ :=
  (2 : ℂ)⁻¹ • (fderiv ℝ b x v' - (ϑ x v' * Complex.I) • b x -
    Complex.I • (fderiv ℝ b x v - (ϑ x v * Complex.I) • b x))

variable (hb : DifferentiableAt ℝ b x) (hf : ContDiffAt ℝ ∞ f x)
  (h1 : ∀ᶠ y in 𝓝 x, b y ⬝ᵥ f y = 1)
  (h : ∀ᶠ y in 𝓝 x, ∀ v, b y ⬝ᵥ fderiv ℝ f y v = -(ϑ y v * Complex.I))

include hb hf h1 h

/-- The part of type `(0, 1)` of the derivative of the covector vanishes at the coordinates. -/
theorem covectorDbar_dotProduct_self (v v' : E) : covectorDbar b ϑ x v v' ⬝ᵥ f x = 0 := by
  have h2 := fun v => fderiv_covector_dotProduct_self hb (hf.differentiableAt (by simp)) h1
    h.self_of_nhds v
  simp only [covectorDbar, smul_dotProduct, sub_dotProduct, h2, h1.self_of_nhds, smul_eq_mul]
  ring

/-- The part of type `(0, 1)` of the derivative of the covector is the part of type `(1, 0)` of the
curvature. -/
theorem covectorDbar_dotProduct_fderiv (hϑ : DifferentiableAt ℝ ϑ x) {v v' : E}
    (hv : fderiv ℝ f x v' + (ϑ x v' * Complex.I) • f x =
      Complex.I • (fderiv ℝ f x v + (ϑ x v * Complex.I) • f x)) (w : E) :
    covectorDbar b ϑ x v v' ⬝ᵥ fderiv ℝ f x w =
      -((fderiv ℝ ϑ x v w - fderiv ℝ ϑ x w v : ℝ) +
        Complex.I * (fderiv ℝ ϑ x v' w - fderiv ℝ ϑ x w v' : ℝ)) / 2 := by
  have h2 := fun v => fderiv_covector_dotProduct_self hb (hf.differentiableAt (by simp)) h1
    h.self_of_nhds v
  have h3 := fderiv_covector_sub hb hf hϑ h v w
  have h4 := fderiv_covector_sub hb hf hϑ h v' w
  have h5 := congrArg (fun ζ => fderiv ℝ b x w ⬝ᵥ ζ) hv
  simp only [dotProduct_add, dotProduct_smul, h2, smul_eq_mul] at h5
  simp only [covectorDbar, smul_dotProduct, sub_dotProduct, h.self_of_nhds, smul_eq_mul]
  linear_combination (h4 - Complex.I * h3 + h5) / 2 +
    (fderiv ℝ ϑ x v w - fderiv ℝ ϑ x w v : ℝ) / 2 * Complex.I_sq

end Derivative

end FurtherTheory.Faithful
