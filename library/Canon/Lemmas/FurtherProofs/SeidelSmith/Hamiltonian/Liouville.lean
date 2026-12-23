/-
The Liouville form of a Hermitian space along families of maps.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Liouville form along maps

The one-form `θ_y(v) = Im ⟪y, v⟫ / 2` of a Hermitian space has the exterior derivative
`Im ⟪v, w⟫`.  This is stated for the pullback to any map, and gives: a map that changes `θ` by the
differential of a function keeps the imaginary part of the Hermitian product.

## Main results

* `SeidelSmith.fderiv_liouville_sub`: the exterior derivative of the pullback of `θ`.
* `SeidelSmith.im_inner_eq_of_exact`: exact maps are symplectic.
-/

open Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The imaginary part of the Hermitian product is antisymmetric. -/
theorem im_inner_symm (v w : E) : (⟪w, v⟫_ℂ).im = -(⟪v, w⟫_ℂ).im := by
  rw [← inner_conj_symm, Complex.conj_im]

/-- The derivative of the Liouville form along a map, applied to a constant vector. -/
theorem fderiv_liouville {u : P → E} {p : P} (hu : ContDiffAt ℝ 2 u p) (v w : P) :
    fderiv ℝ (fun q => (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2) p v =
      ((⟪fderiv ℝ u p v, fderiv ℝ u p w⟫_ℂ).im +
        (⟪u p, fderiv ℝ (fderiv ℝ u) p v w⟫_ℂ).im) / 2 := by
  have h1 : HasFDerivAt u (fderiv ℝ u p) p := (hu.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun q => fderiv ℝ u q w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ u) p)) p :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp p h2
  have h4 := ((imInner E).hasFDerivAt_of_bilinear h1 h3).mul_const (1 / 2)
  have h5 : (fun q => (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2) =
      fun q => imInner E (u q) (fderiv ℝ u q w) * (1 / 2) := funext fun q => by
    rw [imInner_apply, mul_one_div]
  rw [h5, h4.fderiv]
  simp
  ring

/-- **The exterior derivative of the Liouville form** along a map is the imaginary part of the
Hermitian product. -/
theorem fderiv_liouville_sub {u : P → E} {p : P} (hu : ContDiffAt ℝ 2 u p) (v w : P) :
    fderiv ℝ (fun q => (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2) p v -
        fderiv ℝ (fun q => (⟪u q, fderiv ℝ u q v⟫_ℂ).im / 2) p w =
      (⟪fderiv ℝ u p v, fderiv ℝ u p w⟫_ℂ).im := by
  rw [fderiv_liouville hu, fderiv_liouville hu, im_inner_symm (fderiv ℝ u p v),
    (hu.isSymmSndFDerivAt (by simp)).eq v w]
  ring

/-- The value of the Liouville form on the derivative of a map is continuously differentiable. -/
theorem contDiffAt_liouville {u : P → E} {p : P} (hu : ContDiffAt ℝ 2 u p) (w : P) :
    ContDiffAt ℝ 1 (fun q => (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2) p := by
  have h1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ u q w) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact (((imInner E).contDiff.contDiffAt.comp p (hu.of_le (by norm_num))).clm_apply h1).div_const 2

/-- **Exact maps are symplectic.**  If the pullbacks of the Liouville forms to two maps differ by
the differential of a function, then the pullbacks of the imaginary parts of the Hermitian products
agree. -/
theorem im_inner_eq_of_exact {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    {u : P → E} {u' : P → E'} {k : P → ℝ} {p : P} (hu : ContDiffAt ℝ 2 u p)
    (hu' : ContDiffAt ℝ 2 u' p) (hk : ContDiffAt ℝ 2 k p)
    (h : ∀ᶠ q in 𝓝 p, ∀ w, (⟪u' q, fderiv ℝ u' q w⟫_ℂ).im / 2 - (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2 =
      fderiv ℝ k q w) (v w : P) :
    (⟪fderiv ℝ u' p v, fderiv ℝ u' p w⟫_ℂ).im = (⟪fderiv ℝ u p v, fderiv ℝ u p w⟫_ℂ).im := by
  have h1 : ∀ v w, fderiv ℝ (fun q => (⟪u' q, fderiv ℝ u' q w⟫_ℂ).im / 2) p v -
      fderiv ℝ (fun q => (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2) p v = fderiv ℝ (fderiv ℝ k) p v w := by
    intro v w
    have h2 : (fun q => (⟪u' q, fderiv ℝ u' q w⟫_ℂ).im / 2 - (⟪u q, fderiv ℝ u q w⟫_ℂ).im / 2)
        =ᶠ[𝓝 p] fun q => fderiv ℝ k q w := h.mono fun q hq => hq w
    have h3 := congrArg (fun L : P →L[ℝ] ℝ => L v) h2.fderiv_eq
    rw [fderiv_fun_sub ((contDiffAt_liouville hu' w).differentiableAt one_ne_zero)
      ((contDiffAt_liouville hu w).differentiableAt one_ne_zero), fderiv_clm_apply
      ((hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (differentiableAt_const _)] at h3
    simpa using h3
  have h2 := fderiv_liouville_sub hu' v w
  have h3 := fderiv_liouville_sub hu v w
  have h4 := h1 v w
  have h5 := h1 w v
  rw [(hk.isSymmSndFDerivAt (by simp)).eq v w] at h4
  linarith

/-- **Cartan's formula, integrated.**  If along a family `u (q, t)` the product of the velocity with
a moved vector `w` is the derivative along `w` of a function `k`, then the Liouville form changes by
the differential of an integral. -/
theorem liouville_sub_eq_fderiv_integral {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P × ℝ → E} {k : P × ℝ → ℝ} {p w : P}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ u (p, t))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ k (p, t))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (⟪fderiv ℝ u (p, t) (0, 1), fderiv ℝ u (p, t) (w, 0)⟫_ℂ).im =
      fderiv ℝ k (p, t) (w, 0)) :
    (⟪u (p, 1), fderiv ℝ u (p, 1) (w, 0)⟫_ℂ).im / 2 -
        (⟪u (p, 0), fderiv ℝ u (p, 0) (w, 0)⟫_ℂ).im / 2 =
      fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1,
        ((⟪u (q, t), fderiv ℝ u (q, t) (0, 1)⟫_ℂ).im / 2 + k (q, t))) p w := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hθ : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun q => (⟪u q, fderiv ℝ u q v⟫_ℂ).im / 2) (p, t) := fun v t ht =>
    (((imInner E).contDiff.contDiffAt.comp (p, t) (hu t ht)).clm_apply
      (((hu t ht).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).div_const 2
  have hg : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun q => (⟪u q, fderiv ℝ u q (0, 1)⟫_ℂ).im / 2 + k q) (p, t) := fun t ht =>
    (hθ _ t ht).add (hk t ht)
  rw [FurtherTheory.Faithful.fderiv_integral (f := fun q =>
    (⟪u q, fderiv ℝ u q (0, 1)⟫_ℂ).im / 2 + k q) fun t ht => (hg t ht).of_le (by simp)]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t =>
    (⟪u (p, t), fderiv ℝ u (p, t) (w, 0)⟫_ℂ).im / 2) (fun t ht => ?_) ?_).symm
  · rw [uIcc_of_le zero_le_one] at ht
    have hpath : HasDerivAt (fun s : ℝ => (p, s)) ((0 : P), (1 : ℝ)) t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    refine (((hθ (w, 0) t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      hpath).congr_deriv ?_
    rw [fderiv_fun_add ((hθ _ t ht).differentiableAt (by simp))
      ((hk t ht).differentiableAt (by simp)), add_apply, ← h t ht,
      ← fderiv_liouville_sub ((hu t ht).of_le h2)]
    ring
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
    have h3 := ((hg t ht).fderiv_right (m := 0) (by simp)).continuousAt
    exact ((h3.comp (f := fun t : ℝ => (p, t)) (by fun_prop)).clm_apply
      continuousAt_const).continuousWithinAt

end SeidelSmith
