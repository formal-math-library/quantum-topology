/-
The Levi form on a complex vector space.
-/
import Canon.Lemmas.Links3.Complex.Pluriharmonic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The Levi form on a complex vector space

## Main results

* `Published3.ComplexForm.leviForm_apply`: the Levi form in terms of the second derivative.
* `Published3.ComplexForm.leviForm_smul_left`, `Published3.ComplexForm.leviForm_symm`: it is a
  Hermitian form.
* `Published3.ComplexForm.leviForm_eq_del_delBar`: it is the form of the mixed second derivatives.
* `Published3.ComplexForm.ddc_plane`: on the plane `dd^c φ = Δφ dx ∧ dy`.
-/

open scoped Manifold ContDiff Topology Laplacian ComplexConjugate
open Complex (I)

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : E → ℝ} {z : E}

/-- **The Levi form in terms of the second derivative.** -/
theorem leviForm_apply (h : ContDiffAt ℝ 2 φ z) (u v : E) : leviForm E φ z u v =
    ((fderiv ℝ (fderiv ℝ φ) z u v + fderiv ℝ (fderiv ℝ φ) z (I • u) (I • v) : ℝ) +
      (fderiv ℝ (fderiv ℝ φ) z u (I • v) - fderiv ℝ (fderiv ℝ φ) z (I • u) v : ℝ) * I) / 4 := by
  have hs : ∀ a b : E, fderiv ℝ (fderiv ℝ φ) z a b = fderiv ℝ (fderiv ℝ φ) z b a := fun a b =>
    (h.isSymmSndFDerivAt (by simp)) a b
  have h₁ : ddc E φ z ![u, I • v] = _ := extDeriv_dc_apply h u (I • v)
  have h₂ : ddc E φ z ![u, v] = _ := extDeriv_dc_apply h u v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, sub_neg_eq_add, hs (I • v)] at h₁
  rw [hs v] at h₂
  rw [leviForm, h₁, h₂]
  push_cast
  ring

/-- The Levi form is a Hermitian form. -/
theorem leviForm_symm (h : ContDiffAt ℝ 2 φ z) (u v : E) :
    leviForm E φ z v u = conj (leviForm E φ z u v) := by
  have hs : ∀ a b : E, fderiv ℝ (fderiv ℝ φ) z a b = fderiv ℝ (fderiv ℝ φ) z b a := fun a b =>
    (h.isSymmSndFDerivAt (by simp)) a b
  rw [leviForm_apply h, leviForm_apply h, hs v u, hs (I • v), hs v (I • u), hs (I • v) u]
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  simp [h4]
  ring

/-- The Levi form is complex linear in the first argument. -/
theorem leviForm_smul_left (h : ContDiffAt ℝ 2 φ z) (c : ℂ) (u v : E) :
    leviForm E φ z (c • u) v = c * leviForm E φ z u v := by
  have hc : c • u = c.re • u + c.im • I • u := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have hc' : I • c • u = c.re • I • u - c.im • u := by
    rw [hc, smul_add, smul_comm I, smul_comm I, smul_smul I I, Complex.I_mul_I, neg_one_smul,
      smul_neg, sub_eq_add_neg]
  rw [leviForm_apply h, leviForm_apply h, hc', hc]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- The complex derivative `∂_u f = (D_u f - i D_{i u} f) / 2` along a vector. -/
def del (f : E → ℂ) (u z : E) : ℂ := (fderiv ℝ f z u - I * fderiv ℝ f z (I • u)) / 2

/-- The conjugate complex derivative `∂̄_v f = (D_v f + i D_{i v} f) / 2` along a vector. -/
def delBar (f : E → ℂ) (v z : E) : ℂ := (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2

/-- **The Levi form is `∂_u ∂̄_v φ`.** -/
theorem leviForm_eq_del_delBar (h : ContDiffAt ℝ 2 φ z) (u v : E) :
    leviForm E φ z u v = del (delBar (fun w => (φ w : ℂ)) v) u z := by
  have h₁ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ y :=
    (h.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have h₂ : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z :=
    ((h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h₃ : delBar (fun w => (φ w : ℂ)) v =ᶠ[𝓝 z] fun y =>
      ((fderiv ℝ φ y v : ℂ) + I * (fderiv ℝ φ y (I • v) : ℂ)) / 2 := by
    filter_upwards [h₁] with y hy
    have h₄ : fderiv ℝ (fun w => (φ w : ℂ)) y = Complex.ofRealCLM ∘L fderiv ℝ φ y :=
      (Complex.ofRealCLM.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
    rw [delBar, h₄]
    rfl
  have h₅ : ∀ w : E, HasFDerivAt (fun y => (fderiv ℝ φ y w : ℂ))
      (Complex.ofRealCLM ∘L (ContinuousLinearMap.apply ℝ ℝ w ∘L fderiv ℝ (fderiv ℝ φ) z)) z :=
    fun w => Complex.ofRealCLM.hasFDerivAt.comp z
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z h₂)
  have h₆ := (((h₅ v).add ((h₅ (I • v)).const_mul I)).mul_const (2 : ℂ)⁻¹).fderiv
  have h₇ : ∀ u : E, fderiv ℝ (delBar (fun w => (φ w : ℂ)) v) z u =
      (2 : ℂ)⁻¹ * ((fderiv ℝ (fderiv ℝ φ) z u v : ℂ) +
        I * (fderiv ℝ (fderiv ℝ φ) z u (I • v) : ℂ)) := fun u => by
    rw [h₃.fderiv_eq]
    exact congrArg (fun L : E →L[ℝ] ℂ => L u) h₆
  rw [leviForm_apply h, del, h₇, h₇]
  push_cast
  linear_combination (fderiv ℝ (fderiv ℝ φ) z (I • u) (I • v) : ℂ) / 4 * Complex.I_mul_I

/-- **On the plane** `dd^c φ = Δφ dx ∧ dy`. -/
theorem ddc_plane {φ : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    ddc ℂ φ z ![(1 : ℂ), I] = Δ φ z := by
  refine (extDeriv_dc_apply h 1 I).trans ?_
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]
  ring

end Published3.ComplexForm

end
