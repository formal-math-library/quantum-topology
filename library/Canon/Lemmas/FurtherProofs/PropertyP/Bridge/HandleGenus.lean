/-
The annulus with a handle closes up to a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.AddedPoint
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ClosedGenus
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CubicSurface

/-!
# An annulus with a handle

The zeros of `annulusHandle` are an annulus with a handle: over a disc they are the surface of a
cubic polynomial.

## Main result

* `FurtherProofs.PropertyP.isHandle_annulusHandle`
-/

open scoped ContDiff
open Port Real Set Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### A plane with a handle -/

private theorem contDiff_planeHandle : ContDiff ℝ ∞ planeHandle := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1 ^ 2).re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.pow 2)
  have h3 (c : ℝ) {f : ℂ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun q => 1 - smoothTransition (f q - c) :=
    contDiff_const.sub (smoothTransition.contDiff.comp (hf.sub contDiff_const))
  have h4 := (h3 3 h1).mul (h3 4 (contDiff_snd.pow 2))
  exact (h4.mul (((contDiff_snd.pow 3).add ((h1.sub contDiff_const).mul contDiff_snd)).add
    ((h3 2 h1).mul h2))).add ((contDiff_const.sub h4).mul contDiff_snd)

/-- The outer cut-off of the handle. -/
private def outerCut (q : ℂ × ℝ) : ℝ :=
  (1 - smoothTransition (‖q.1‖ ^ 2 - 3)) * (1 - smoothTransition (q.2 ^ 2 - 4))

/-- The constant term of the equation of the handle. -/
private def innerTerm (w : ℂ) : ℝ := (1 - smoothTransition (‖w‖ ^ 2 - 2)) * (w ^ 2).re

private theorem planeHandle_eq (q : ℂ × ℝ) : planeHandle q = outerCut q *
    (q.2 * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 1) + innerTerm q.1) + (1 - outerCut q) * q.2 := by
  rw [planeHandle, outerCut, innerTerm]
  ring

private theorem outerCut_mem (q : ℂ × ℝ) : outerCut q ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothTransition.le_one (‖q.1‖ ^ 2 - 3)
  have h2 := smoothTransition.le_one (q.2 ^ 2 - 4)
  have h3 := smoothTransition.nonneg (‖q.1‖ ^ 2 - 3)
  have h4 := smoothTransition.nonneg (q.2 ^ 2 - 4)
  exact ⟨mul_nonneg (by linarith) (by linarith), mul_le_one₀ (by linarith) (by linarith)
    (by linarith)⟩

private theorem outerCut_eq_one {q : ℂ × ℝ} (h1 : ‖q.1‖ ^ 2 ≤ 3) (h2 : q.2 ^ 2 ≤ 4) :
    outerCut q = 1 := by
  rw [outerCut, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- Off a small box the handle is the height. -/
theorem planeHandle_of_le {q : ℂ × ℝ} (h : 4 ≤ ‖q.1‖ ^ 2 ∨ 5 ≤ q.2 ^ 2) :
    planeHandle q = q.2 := by
  have h1 : outerCut q = 0 := by
    rw [outerCut, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm, eq_comm (a := (1 : ℝ)),
      smoothTransition.eq_one_iff_one_le, smoothTransition.eq_one_iff_one_le]
    exact h.imp (fun h => by linarith) fun h => by linarith
  rw [planeHandle_eq, h1]
  ring

private theorem abs_innerTerm_le (w : ℂ) : |innerTerm w| ≤ ‖w‖ ^ 2 := by
  have h1 := smoothTransition.le_one (‖w‖ ^ 2 - 2)
  have h2 := smoothTransition.nonneg (‖w‖ ^ 2 - 2)
  have h3 := Complex.abs_re_le_norm (w ^ 2)
  rw [norm_pow] at h3
  rw [innerTerm, abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg (w ^ 2).re]

private theorem innerTerm_eq_zero {w : ℂ} (h : 3 ≤ ‖w‖ ^ 2) : innerTerm w = 0 := by
  rw [innerTerm, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

/-- The surfaces lie between the heights `-1` and `1`. -/
private theorem abs_le_one_of_eq_zero {a c r t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : |c| ≤ r ^ 2)
    (h : a * (t * (t ^ 2 + r ^ 2 - 1) + c) + (1 - a) * t = 0) : |t| ≤ 1 := by
  by_contra! h1
  have h2 : 1 < t ^ 2 := (one_lt_sq_iff_one_lt_abs t).2 h1
  have h3 : -(r ^ 2 * |t|) ≤ c * t := by
    have h4 := neg_abs_le (c * t)
    rw [abs_mul] at h4
    nlinarith [abs_nonneg t]
  have h4 : 0 < t * (t * (t ^ 2 + r ^ 2 - 1) + c) := by
    have h5 : |t| ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith
    nlinarith [sq_nonneg r]
  have h5 : 0 < a * (t * (t * (t ^ 2 + r ^ 2 - 1) + c)) + (1 - a) * t ^ 2 := by
    rcases ha.1.eq_or_lt with h6 | h6
    · rw [← h6]
      linarith
    · nlinarith [mul_pos h6 h4, ha.2]
  exact h5.ne' (by linear_combination t * h)

private theorem planeHandle_eq_zero_iff_of_le {q : ℂ × ℝ} (h : 3 ≤ ‖q.1‖ ^ 2) :
    planeHandle q = 0 ↔ q.2 = 0 := by
  obtain ⟨h1, h2⟩ := outerCut_mem q
  have h3 : 0 < outerCut q * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 2) + 1 := by
    nlinarith [mul_nonneg h1 (by nlinarith [sq_nonneg q.2] : 0 ≤ q.2 ^ 2 + ‖q.1‖ ^ 2 - 2)]
  have h4 : planeHandle q = (outerCut q * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 2) + 1) * q.2 := by
    rw [planeHandle_eq, innerTerm_eq_zero h]
    ring
  rw [h4, mul_eq_zero, or_iff_right h3.ne']

/-- The plane with a handle is the surface of a cubic polynomial. -/
private theorem planeHandle_eq_zero_iff (q : ℂ × ℝ) : planeHandle q = 0 ↔
    q.2 * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 1) + innerTerm q.1 = 0 := by
  have h1 := outerCut_mem q
  rcases le_total 3 (‖q.1‖ ^ 2) with h2 | h2
  · have h3 : 0 < q.2 ^ 2 + ‖q.1‖ ^ 2 - 1 := by nlinarith [sq_nonneg q.2]
    rw [planeHandle_eq_zero_iff_of_le h2, innerTerm_eq_zero h2, add_zero, mul_eq_zero,
      or_iff_left h3.ne']
  · suffices h3 : |q.2| ≤ 1 → outerCut q = 1 by
      rw [planeHandle_eq]
      constructor <;> intro h4
      · have h5 := h4
        rw [h3 (abs_le_one_of_eq_zero h1 (abs_innerTerm_le _) h4)] at h5
        linarith
      · rw [h3 (abs_le_one_of_eq_zero ⟨zero_le_one, le_rfl⟩ (abs_innerTerm_le q.1)
          (by linarith))]
        linarith
    intro h3
    exact outerCut_eq_one h2 (by nlinarith [sq_abs q.2, abs_nonneg q.2])

/-- Zero is a regular value. -/
private theorem fderiv_planeHandle_ne_zero {q : ℂ × ℝ} (h : planeHandle q = 0) :
    fderiv ℝ planeHandle q ≠ 0 := by
  intro h0
  have hd : HasFDerivAt planeHandle (0 : ℂ × ℝ →L[ℝ] ℝ) q :=
    h0 ▸ (contDiff_planeHandle.differentiable (by simp) q).hasFDerivAt
  obtain ⟨z, t⟩ := q
  have ht : |t| ≤ 1 := abs_le_one_of_eq_zero (outerCut_mem (z, t)) (abs_innerTerm_le z)
    ((planeHandle_eq (z, t)).symm.trans h)
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  -- the derivative with respect to the height
  have h1 : outerCut (z, t) * (3 * t ^ 2 + ‖z‖ ^ 2 - 1) + (1 - outerCut (z, t)) = 0 := by
    have h2 : HasDerivAt (fun s => planeHandle (z, s)) 0 t :=
      HasFDerivAt.comp_hasDerivAt (f := fun s => (z, s)) t hd
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    have h3 {s : ℝ} (hs : s ∈ Ioo (-2) 2) :
        outerCut (z, s) = 1 - smoothTransition (‖z‖ ^ 2 - 3) := by
      have h4 : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
      rw [outerCut, smoothTransition.zero_of_nonpos (by linarith : s ^ 2 - 4 ≤ 0), sub_zero,
        mul_one]
    rw [h3 ⟨by linarith, by linarith⟩]
    set a := 1 - smoothTransition (‖z‖ ^ 2 - 3)
    have h4 : HasDerivAt (fun s => a * (s * (s ^ 2 + ‖z‖ ^ 2 - 1) + innerTerm z) + (1 - a) * s)
        (a * (3 * t ^ 2 + ‖z‖ ^ 2 - 1) + (1 - a)) t := by
      have h5 := ((((hasDerivAt_id t).mul ((((hasDerivAt_id t).pow 2).add_const
        (‖z‖ ^ 2)).sub_const 1)).add_const (innerTerm z)).const_mul a).add
          ((hasDerivAt_id t).const_mul (1 - a))
      refine h5.congr_deriv ?_
      simp only [id, Pi.pow_apply, Nat.cast_ofNat]
      ring
    refine (h4.congr_of_eventuallyEq ?_).unique h2
    filter_upwards [Ioo_mem_nhds (by linarith : -2 < t) (by linarith : t < 2)] with s hs
    rw [planeHandle_eq, h3 hs]
  have h2 : ‖z‖ ^ 2 < 2 := by
    by_contra! h2
    nlinarith [mul_nonneg (outerCut_mem (z, t)).1 (by nlinarith : 0 ≤ 3 * t ^ 2 + ‖z‖ ^ 2 - 2)]
  rw [outerCut_eq_one (by linarith) (by nlinarith : t ^ 2 ≤ 4)] at h1
  have hn (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  -- the derivative along the plane
  have h3 (v : ℂ) : t * (2 * (z.re * v.re + z.im * v.im)) +
      2 * (z.re * v.re - z.im * v.im) = 0 := by
    have h4 : HasDerivAt (fun s : ℝ => planeHandle (z + s * v, t)) 0 0 := by
      have h5 : HasDerivAt (fun s : ℝ => ((z + s * v, t) : ℂ × ℝ)) (v, 0) 0 :=
        (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const v).const_add z |>.congr_deriv
          (by simp)).prodMk (hasDerivAt_const 0 t)
      exact HasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => ((z + s * v, t) : ℂ × ℝ)) 0 hd h5
        (by simp)
    have h5 (c₀ c₁ c₂ : ℝ) : HasDerivAt (fun s => c₀ + s * c₁ + s ^ 2 * c₂) c₁ 0 := by
      have h6 := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀).add
        (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c₂)
      exact h6.congr_deriv (by simp)
    refine ((h5 (t * (t ^ 2 + ‖z‖ ^ 2 - 1) + (z ^ 2).re) _ (t * ‖v‖ ^ 2 +
      (v ^ 2).re)).congr_of_eventuallyEq ?_).unique h4
    have h6 : ∀ᶠ s : ℝ in 𝓝 0, ‖z + s * v‖ ^ 2 < 2 :=
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h2))
    filter_upwards [h6] with s hs
    rw [planeHandle_eq, outerCut_eq_one (by dsimp only; linarith) (by nlinarith : t ^ 2 ≤ 4),
      innerTerm, smoothTransition.zero_of_nonpos (by dsimp only; linarith)]
    simp only [hn, sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h4 : (1 + t) * z.re = 0 := by
    have h4 := h3 1
    rw [Complex.one_re, Complex.one_im] at h4
    linarith
  have h5 : (1 - t) * z.im = 0 := by
    have h5 := h3 Complex.I
    rw [Complex.I_re, Complex.I_im] at h5
    linarith
  have h6 : t ^ 2 < 1 := by nlinarith [sq_nonneg ‖z‖]
  obtain ⟨h7, h8⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one t).1 h6)
  have h9 : z = 0 := Complex.ext ((mul_eq_zero.1 h4).resolve_left (by linarith))
    ((mul_eq_zero.1 h5).resolve_left (by linarith))
  rw [planeHandle_eq_zero_iff, h9] at h
  have h10 : t * (t ^ 2 - 1) = 0 := by simpa [innerTerm] using h
  rw [h9, norm_zero] at h1
  rcases mul_eq_zero.1 h10 with h | h
  · norm_num [h] at h1
  · linarith

/-! ### An annulus with a handle -/

/-- Away from a small box the function `annulusHandle` is the height. -/
private theorem annulusHandle_eq {y : ℂ × ℝ} (h : 1 ≤ |Real.log ‖y.1‖| ∨ 1 / 2 ≤ |y.2|) :
    annulusHandle y = y.2 := by
  rw [annulusHandle, planeHandle_of_le, mul_div_cancel_left₀ _ (by norm_num)]
  refine h.imp (fun h => ?_) fun h => ?_
  · have h1 := Complex.abs_re_le_norm (Complex.log y.1)
    rw [Complex.log_re] at h1
    rw [norm_mul, Complex.norm_ofNat]
    nlinarith
  · rw [← sq_abs, abs_mul, Nat.abs_ofNat]
    nlinarith

/-- The function `annulusHandle` is the height on the left half-plane. -/
private theorem annulusHandle_eq_of_neg {y : ℂ × ℝ} (h : y.1.re < 0) : annulusHandle y = y.2 := by
  rw [annulusHandle, planeHandle_of_le, mul_div_cancel_left₀ _ (by norm_num)]
  have h1 := Complex.abs_im_le_norm (Complex.log y.1)
  have h2 := not_le.1 (mt Complex.abs_arg_le_pi_div_two_iff.1 h.not_ge)
  have h3 := Real.two_le_pi
  rw [Complex.log_im] at h1
  rw [norm_mul, Complex.norm_ofNat]
  left
  nlinarith

private theorem mem_slitPlane {ζ : ℂ} (h0 : ζ ≠ 0) (h : ¬ζ.re < 0) : ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h1
  exact h0 (Complex.ext (le_antisymm h1.1 (not_lt.1 h)) h1.2)

private theorem annulusHandle_eventuallyEq {y : ℂ × ℝ} (h : y.1.re < 0) :
    annulusHandle =ᶠ[𝓝 y] Prod.snd := by
  filter_upwards [(Complex.continuous_re.comp continuous_fst).continuousAt.eventually_lt
    continuousAt_const h] with x hx using annulusHandle_eq_of_neg hx

private theorem contDiffAt_annulusHandle {y : ℂ × ℝ} (hy : y.1 ≠ 0) :
    ContDiffAt ℝ ∞ annulusHandle y := by
  by_cases h : y.1.re < 0
  · exact contDiffAt_snd.congr_of_eventuallyEq (annulusHandle_eventuallyEq h)
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => Complex.log y.1) y :=
      ((Complex.contDiffAt_log (mem_slitPlane hy h)).restrict_scalars ℝ).comp y contDiffAt_fst
    exact (contDiff_planeHandle.contDiffAt.comp y ((contDiffAt_const.mul h1).prodMk
      (contDiffAt_const.mul contDiffAt_snd))).div_const 5

private theorem fderiv_annulusHandle_ne_zero {y : ℂ × ℝ} (hy : y.1 ≠ 0) (h : annulusHandle y = 0) :
    fderiv ℝ annulusHandle y ≠ 0 := by
  by_cases h0 : y.1.re < 0
  · rw [(annulusHandle_eventuallyEq h0).fderiv_eq, fderiv_snd]
    intro h1
    simpa using DFunLike.congr_fun h1 ((0 : ℂ), (1 : ℝ))
  intro h1
  have h2 : HasFDerivAt annulusHandle (0 : ℂ × ℝ →L[ℝ] ℝ) y :=
    h1 ▸ ((contDiffAt_annulusHandle hy).differentiableAt (by simp)).hasFDerivAt
  let q : ℂ × ℝ := (2 * Complex.log y.1, 5 * y.2)
  let ψ (p : ℂ × ℝ) : ℂ × ℝ := (Complex.exp (p.1 / 2), p.2 / 5)
  have hψ : ψ q = y := by
    show (Complex.exp (2 * Complex.log y.1 / 2), 5 * y.2 / 5) = y
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log hy,
      mul_div_cancel_left₀ _ (by norm_num)]
  have h3 : HasFDerivAt (fun p => 5 * annulusHandle (ψ p)) (0 : ℂ × ℝ →L[ℝ] ℝ) q := by
    have h4 : DifferentiableAt ℝ ψ q := by fun_prop
    exact ((HasFDerivAt.comp q (hψ.symm ▸ h2) h4.hasFDerivAt).const_mul 5).congr_fderiv
      (by rw [ContinuousLinearMap.zero_comp, smul_zero])
  refine fderiv_planeHandle_ne_zero (q := q) ?_ (h3.congr_of_eventuallyEq ?_).fderiv
  · have h4 : planeHandle q / 5 = 0 := h
    linarith
  · have h4 : q.1.im / 2 ∈ Ioo (-π) π := by
      have h5 : q.1.im / 2 = y.1.arg := by
        show (2 * Complex.log y.1).im / 2 = _
        simp [Complex.log_im]
      rw [h5]
      exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne
        (Complex.mem_slitPlane_iff_arg.1 (mem_slitPlane hy h0)).1⟩
    have h5 : ∀ᶠ p : ℂ × ℝ in 𝓝 q, p.1.im / 2 ∈ Ioo (-π) π :=
      ContinuousAt.eventually_mem (by fun_prop) (Ioo_mem_nhds h4.1 h4.2)
    filter_upwards [h5] with p hp
    show planeHandle p =
      5 * (planeHandle (2 * Complex.log (Complex.exp (p.1 / 2)), 5 * (p.2 / 5)) / 5)
    rw [Complex.log_exp (by simpa using hp.1) (by simpa using hp.2.le),
      mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ (by norm_num),
      mul_div_cancel₀ _ (by norm_num)]

private theorem isConnected_and_hasEulerChar_annulusHandle :
    IsConnected {y | y.1 ≠ 0 ∧ closedUp annulusHandle y = 0} ∧
      HasEulerChar {y | y.1 ≠ 0 ∧ closedUp annulusHandle y = 0} (-2) := by
  obtain ⟨h1, h2⟩ := isConnected_and_hasEulerChar_cubic (r := 1) (R := 2) le_rfl one_lt_two
    (c := innerTerm) (by
      unfold innerTerm
      exact ((continuous_const.sub (smoothTransition.continuous.comp (by fun_prop))).mul
        (Complex.continuous_re.comp (by fun_prop))).continuousOn) fun w hw => by
    rw [innerTerm, smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w]), sub_zero,
      one_mul]
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ 5 (by norm_num))
  have h3 (q : ℂ × ℝ) : (‖q.1‖ < 2 ∧ annulusHandle (Complex.exp (q.1 / 2), q.2) = 0) ↔
      e q ∈ {q : ℂ × ℝ | ‖q.1‖ < 2 ∧ q.2 * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 1) + innerTerm q.1 = 0} := by
    refine and_congr_right fun h4 => ?_
    have h5 := (Complex.abs_im_le_norm q.1).trans_lt h4
    have h6 : (q.1 / 2).im ∈ Ioo (-1) 1 := by
      rw [Complex.div_ofNat_im]
      exact ⟨by linarith [(abs_lt.1 h5).1], by linarith [(abs_lt.1 h5).2]⟩
    rw [annulusHandle, Complex.log_exp (by linarith [h6.1, two_le_pi])
      (by linarith [h6.2, two_le_pi]), mul_div_cancel₀ _ two_ne_zero, div_eq_zero_iff,
      or_iff_left (by norm_num)]
    exact planeHandle_eq_zero_iff (q.1, 5 * q.2)
  have e' := e.subtype h3
  have := isConnected_iff_connectedSpace.1 h1
  exact isConnected_and_hasEulerChar_closedUp (fun _ _ => annulusHandle_eq)
    (fun y hy h4 => by
      rw [annulusHandle, div_eq_zero_iff, or_iff_left (by norm_num)]
      exact (planeHandle_eq_zero_iff_of_le (q := (2 * Complex.log y.1, 5 * y.2)) h4).trans
        (mul_eq_zero_iff_left (by norm_num)))
    (isConnected_iff_connectedSpace.2 (e'.symm.surjective.connectedSpace e'.symm.continuous))
    (h2.of_homeomorph e'.symm)

/-- **The zeros of `annulusHandle` are an annulus with a handle.** -/
theorem isHandle_annulusHandle : IsHandle annulusHandle where
  contDiffOn _ hy := (contDiffAt_annulusHandle hy).contDiffWithinAt
  apply_eq _ h := annulusHandle_eq h
  fderiv_ne_zero := fderiv_annulusHandle_ne_zero
  isConnected := isConnected_and_hasEulerChar_annulusHandle.1
  eulerCharacteristic_eq :=
    eulerCharacteristic_eq_of_hasEulerChar isConnected_and_hasEulerChar_annulusHandle.2

end FurtherProofs.PropertyP
