import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PositiveLine
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint

/-!
# The Levi form of a holomorphic frame

In a frame of a line bundle over an open set of a complex vector space, with connection form
`√-1 A`, a holomorphic frame is a function `F` without zeros whose covariant derivative is complex
linear.  The Levi form of `-log |F|²` is then given by the curvature `dA`.

## Main results

* `FurtherTheory.Faithful.dBar_dHol_neg_log`, `FurtherTheory.Faithful.sum_levi_mul_eq`: the formula.
* `FurtherTheory.Faithful.posDef_levi`: the Levi form is positive where the curvature is.
-/

open Disproofs
open scoped ContDiff ComplexConjugate ComplexOrder Topology Matrix

noncomputable section

namespace FurtherTheory.Faithful

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : V → V →L[ℝ] ℝ} {F : V → ℂ}
  {U : Set V} {z : V}

/-- The logarithmic derivative `(dF + √-1 F A) / F`. -/
def logCov (A : V → V →L[ℝ] ℝ) (F : V → ℂ) (v z : V) : ℂ :=
  fderiv ℝ F z v / F z + Complex.I * A z v

theorem logCov_eq (h0 : F z ≠ 0) (v : V) : logCov A F v z = frameCov A 1 F z v / F z := by
  simp only [logCov, frameCov, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Nat.cast_one, one_mul]
  field_simp

/-- The derivative of type `(1, 0)` of `-log |F|²` for a holomorphic frame `F`. -/
theorem dHol_neg_log (hF : DifferentiableAt ℝ F z) (h0 : F z ≠ 0)
    (hol : ∀ v, frameCov A 1 F z (Complex.I • v) = Complex.I * frameCov A 1 F z v) (v : V) :
    dHol v (fun y => ((-Real.log (‖F y‖ ^ 2) : ℝ) : ℂ)) z = -logCov A F v z := by
  have hn : HasFDerivAt (fun y => ‖F y‖ ^ 2) (2 • (innerSL ℝ (F z)).comp (fderiv ℝ F z)) z :=
    hF.hasFDerivAt.norm_sq
  have hd : ∀ w, fderiv ℝ (fun y => ((-Real.log (‖F y‖ ^ 2) : ℝ) : ℂ)) z w =
      ((-2 * (logCov A F w z).re : ℝ) : ℂ) := fun w => by
    have h : HasFDerivAt (fun y => ((-Real.log (‖F y‖ ^ 2) : ℝ) : ℂ))
        (Complex.ofRealCLM ∘L (-((‖F z‖ ^ 2)⁻¹ • (2 • (innerSL ℝ (F z)).comp (fderiv ℝ F z))))) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hn.log (by simpa using h0)).neg
    rw [h.fderiv]
    have h1 : (logCov A F w z).re = (‖F z‖ ^ 2)⁻¹ * inner ℝ (F z) (fderiv ℝ F z w) := by
      rw [logCov, Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero,
        Complex.div_re, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_eq_norm_sq]
      ring
    simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, h1]
    push_cast
    ring
  have hI : logCov A F (Complex.I • v) z = Complex.I * logCov A F v z := by
    rw [logCov_eq h0, logCov_eq h0, hol, mul_div_assoc]
  rw [dHol, wirtinger, hd, hd, hI, smul_eq_mul, smul_eq_mul, Complex.I_mul_re]
  push_cast
  conv_rhs => rw [← Complex.re_add_im (logCov A F v z)]
  ring

/-- **The second derivative of `-log |F|²`** for a holomorphic frame `F`, in terms of the curvature
`dA`. -/
theorem dBar_dHol_neg_log (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hF : ContDiffOn ℝ ∞ F U)
    (h0 : ∀ y ∈ U, F y ≠ 0)
    (hol : ∀ y ∈ U, ∀ v, frameCov A 1 F y (Complex.I • v) = Complex.I * frameCov A 1 F y v)
    (hz : z ∈ U) (v w : V) :
    dBar w (dHol v fun y => ((-Real.log (‖F y‖ ^ 2) : ℝ) : ℂ)) z =
      ((fderiv ℝ A z (Complex.I • w) v - fderiv ℝ A z v (Complex.I • w) : ℝ) -
        Complex.I * (fderiv ℝ A z w v - fderiv ℝ A z v w : ℝ)) / 2 := by
  have hd : ∀ y ∈ U, DifferentiableAt ℝ F y := fun y hy =>
    (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h1 : dHol v (fun y => ((-Real.log (‖F y‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun y => -logCov A F v y := by
    filter_upwards [hU.mem_nhds hz] with y hy using dHol_neg_log (hd y hy) (h0 y hy) (hol y hy) v
  have hAd : DifferentiableAt ℝ A z := (hA.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hFF : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hL := fun v => ((hFF.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).mul
    ((hasFDerivAt_inv' (h0 z hz)).comp z (hd z hz).hasFDerivAt)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z
        (hAd.hasFDerivAt.clm_apply (hasFDerivAt_const v z))).const_mul Complex.I)
  have hLd : ∀ v, DifferentiableAt ℝ (logCov A F v) z := fun v => (hL v).differentiableAt
  have h2 : ∀ v w, fderiv ℝ (logCov A F v) z w =
      fderiv ℝ (fderiv ℝ F) z w v / F z - fderiv ℝ F z v * fderiv ℝ F z w / F z ^ 2 +
        Complex.I * fderiv ℝ A z w v := fun v w => by
    rw [show fderiv ℝ (logCov A F v) z = _ from (hL v).fderiv]
    simp [div_eq_mul_inv]
    ring
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ F) z w v = fderiv ℝ (fderiv ℝ F) z v w := fun v w =>
    (hF.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) w v
  have h3 : ∀ v w, fderiv ℝ (logCov A F v) z w = fderiv ℝ (logCov A F w) z v +
      Complex.I * (fderiv ℝ A z w v - fderiv ℝ A z v w : ℝ) := fun v w => by
    rw [h2, h2, hsymm]
    push_cast
    ring
  have h4 : fderiv ℝ (logCov A F (Complex.I • w)) z v =
      Complex.I * fderiv ℝ (logCov A F w) z v := by
    have e1 : logCov A F (Complex.I • w) =ᶠ[𝓝 z] fun y => Complex.I * logCov A F w y := by
      filter_upwards [hU.mem_nhds hz] with y hy
      rw [logCov_eq (h0 y hy), logCov_eq (h0 y hy), hol y hy, mul_div_assoc]
    rw [e1.fderiv_eq, fderiv_const_mul (hLd w)]
    rfl
  have h5 : wirtinger Complex.I w (fun y => -logCov A F v y) z =
      -((fderiv ℝ (logCov A F v) z w +
        Complex.I * fderiv ℝ (logCov A F v) z (Complex.I • w)) / 2) := by
    rw [wirtinger, fderiv_fun_neg]
    simp only [neg_apply, smul_eq_mul]
    ring
  rw [dBar, wirtinger_congr h1, h5, h3 v w, h3 v (Complex.I • w), h4]
  linear_combination -(fderiv ℝ (logCov A F w) z v / 2 +
    ((fderiv ℝ A z (Complex.I • w) v - fderiv ℝ A z v (Complex.I • w) : ℝ) : ℂ) / 2) *
      Complex.I_mul_I

end General

variable {m : ℕ} {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}

/-- The Levi form on two vectors. -/
theorem sum_levi_mul (hφ : ContDiffAt ℝ ∞ φ z) (v w : Fin m → ℂ) :
    ∑ a, ∑ c, v a * levi φ z a c * conj (w c) =
      dBar w (dHol v fun y => (φ y : ℂ)) z := by
  have hφ' : ContDiffAt ℝ ∞ (fun y => (φ y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ
  have h1 : dHol v (fun y => (φ y : ℂ)) = fun y =>
      ∑ a, v a * dHol (Pi.single a 1) (fun y => (φ y : ℂ)) y := funext fun y => dHol_eq_sum _ _ _
  have h2 : ∀ a, DifferentiableAt ℝ (dHol (Pi.single a 1) fun y => (φ y : ℂ)) z := fun a =>
    (contDiffAt_wirtinger hφ' _ _).differentiableAt (by simp)
  rw [h1, dBar, wirtinger_sum fun a _ => (h2 a).const_mul (v a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (wirtinger_const_smul (v a) (h2 a)).symm
  rw [show wirtinger Complex.I w _ z = _ from dBar_eq_sum w _ z, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [levi, Matrix.of_apply, smul_eq_mul]
  ring

variable {A : (Fin m → ℂ) → (Fin m → ℂ) →L[ℝ] ℝ} {F : (Fin m → ℂ) → ℂ} {U : Set (Fin m → ℂ)}
  (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hF : ContDiffOn ℝ ∞ F U) (h0 : ∀ y ∈ U, F y ≠ 0)
  (hol : ∀ y ∈ U, ∀ v, frameCov A 1 F y (Complex.I • v) = Complex.I * frameCov A 1 F y v)
  (hφ : ∀ y ∈ U, φ y = -Real.log (‖F y‖ ^ 2)) (hz : z ∈ U)
  {C : (Fin m → ℂ) → (Fin m → ℂ) → ℝ} (hC : ∀ v w, C v w = fderiv ℝ A z w v - fderiv ℝ A z v w)
include hU hA hF h0 hol hφ hz hC

/-- **The Levi form of the potential of a holomorphic frame**, in terms of the curvature `C`. -/
theorem sum_levi_mul_eq (v w : Fin m → ℂ) : ∑ a, ∑ c, v a * levi φ z a c * conj (w c) =
    (C v (Complex.I • w) - Complex.I * C v w) / 2 := by
  have h1 : (fun y => ((-Real.log (‖F y‖ ^ 2) : ℝ) : ℂ)) =ᶠ[𝓝 z] fun y => (φ y : ℂ) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [hφ y hy]
  have h2 : ContDiffAt ℝ ∞ φ z := by
    have h := hF.contDiffAt (hU.mem_nhds hz)
    refine (((h.norm_sq ℝ).log (by simpa using h0 z hz)).neg).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with y hy using hφ y hy
  rw [sum_levi_mul h2, hC, hC, ← dBar_dHol_neg_log hU hA hF h0 hol hz v w]
  refine (wirtinger_congr ?_).symm
  filter_upwards [h1.eventuallyEq_nhds] with y hy using wirtinger_congr hy

/-- **The Levi form is positive where the curvature is.** -/
theorem posDef_levi (hI : ∀ v w, C (Complex.I • v) (Complex.I • w) = C v w)
    (hpos : ∀ v ≠ 0, 0 < C v (Complex.I • v)) : (levi φ z).PosDef := by
  have hs := sum_levi_mul_eq hU hA hF h0 hol hφ hz hC
  have hanti : ∀ v w, C v w = -C w v := fun v w => by rw [hC, hC]; ring
  have hneg : ∀ v w, C v (-w) = -C v w := fun v w => by simp [hC]; ring
  have hsymm : ∀ v w, C v (Complex.I • w) = C w (Complex.I • v) := fun v w => by
    rw [← hI v, smul_smul, Complex.I_mul_I, neg_one_smul, hneg, ← hanti]
  have hentry : ∀ a c, levi φ z a c =
      (C (Pi.single a 1) (Complex.I • Pi.single c 1) -
        Complex.I * C (Pi.single a 1) (Pi.single c 1)) / 2 := fun a c => by
    rw [← hs]
    simp [Pi.single_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun a c => ?_)
    fun v hv => ?_
  · rw [hentry, hentry, hsymm, hanti (Pi.single c 1) (Pi.single a 1)]
    simp [sub_eq_add_neg]
  · have h1 : star v ⬝ᵥ (levi φ z).mulVec v = ((C (star v) (Complex.I • star v) / 2 : ℝ) : ℂ) := by
      have h2 := hs (star v) (star v)
      rw [show C (star v) (star v) = 0 by linarith [hanti (star v) (star v)]] at h2
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      refine Eq.trans ?_ (h2.trans (by simp))
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, Complex.star_def,
        Complex.conj_conj, mul_assoc]
    rw [h1, Complex.zero_lt_real]
    exact half_pos (hpos _ (star_ne_zero.2 hv))

end FurtherTheory.Faithful
