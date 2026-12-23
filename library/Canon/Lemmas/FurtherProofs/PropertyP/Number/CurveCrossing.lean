/-
The common negative point of the two functions on the curve of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCover
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.CrossedPair

/-!
# The common negative point of the two functions

The two functions `curveFun` on the curve of genus two are both negative at one point only, the
zero of the third root, and there the differentials of their arguments are independent.

## Main definition

* `FurtherProofs.PropertyP.curveDirection`: the directions of the functions.

## Main results

* `FurtherProofs.PropertyP.mfderiv_root_ne_zero`: the third root has a simple zero.
* `FurtherProofs.PropertyP.isCrossedPair_curveDirection`
-/

open FloerAnalysis.Diag.Hyperelliptic
open Set Filter Topology
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

/-- Where the third root vanishes, its derivative does not. -/
theorem mfderiv_root_ne_zero {r₀ : Curve 2} {v : Curve 2 → Fin 4 → ℂ}
    (hv : ∀ m, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun r => v r m) r₀)
    (h : ∀ᶠ r in 𝓝 r₀, IsCurveLift r (v r)) (h0 : v r₀ 2 = 0) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun r => v r 2) r₀ ≠ 0 := by
  intro h1
  set e := chartAt ℂ r₀
  set z₀ := e r₀
  have he : e.symm z₀ = r₀ := e.left_inv (mem_chart_source ℂ r₀)
  have hz₀ : z₀ ∈ e.target := mem_chart_target ℂ r₀
  have hd : ∀ m, HasFDerivAt (fun z => v (e.symm z) m)
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun r => v r m) r₀ : ℂ →L[ℂ] ℂ) z₀ := fun m =>
    (hv m).hasMFDerivAt.2.hasFDerivAt (by simp)
  obtain ⟨D, hm⟩ : ∃ D : Fin 4 → ℂ, ∀ m, HasDerivAt (fun z => v (e.symm z) m) (D m) z₀ :=
    ⟨fun m => deriv (fun z => v (e.symm z) m) z₀, fun m => (hd m).differentiableAt.hasDerivAt⟩
  have hD : D 2 = 0 := by
    have h2 := (hv 2).hasMFDerivAt.2.hasFDerivAt (by simp)
    rw [h1] at h2
    have h3 : HasFDerivAt (fun z => v (e.symm z) 2) (0 : ℂ →L[ℂ] ℂ) z₀ := h2
    exact (hm 2).unique h3.hasDerivAt
  -- the homogeneous coordinates as functions of the roots
  let p : (Fin 4 → ℂ) → ℂ := fun v => (v 1 ^ 2 - v 0 ^ 2 / 7) / 2
  let q : (Fin 4 → ℂ) → ℂ := fun v => v 0 ^ 2 / 21 - p v
  have hpq : ∀ {r v}, IsCurveLift r v → (p v ≠ 0 ∨ q v ≠ 0) ∧ v 2 ^ 2 = -(26 * p v + 24 * q v) ∧
      val r = enc 2 (p v) (q v) (∏ m, v m) := by
    rintro r v ⟨p', q', hpq, hv, hr⟩
    have v0 : v 0 ^ 2 = 21 * (p' + q') := hv 0
    have v1 : v 1 ^ 2 = 5 * p' + 3 * q' := hv 1
    have hp : p v = p' := by
      simp only [p, v0, v1]
      ring
    have hq : q v = q' := by
      simp only [q, hp, v0]
      ring
    rw [hp, hq]
    exact ⟨hpq, hv 2, hr⟩
  have hev : ∀ᶠ z in 𝓝 z₀, IsCurveLift (e.symm z) (v (e.symm z)) :=
    (e.continuousAt_symm hz₀).eventually (he.symm ▸ h)
  obtain ⟨p', hp⟩ : ∃ p', HasDerivAt (fun z => p (v (e.symm z))) p' z₀ :=
    ⟨_, (((hm 1).fun_pow 2).fun_sub (((hm 0).fun_pow 2).div_const 7)).div_const 2⟩
  obtain ⟨q', hq⟩ : ∃ q', HasDerivAt (fun z => q (v (e.symm z))) q' z₀ :=
    ⟨_, (((hm 0).fun_pow 2).div_const 21).fun_sub hp⟩
  have h2 := hpq h.self_of_nhds
  have h3 : 26 * p' + 24 * q' = 0 := by
    have h4 := (hm 2).fun_pow 2
    have h5 := ((hp.const_mul 26).fun_add (hq.const_mul 24)).fun_neg.unique
      (h4.congr_of_eventuallyEq (hev.mono fun z hz => (hpq hz).2.1.symm))
    rw [hD, mul_zero, neg_eq_zero] at h5
    exact h5
  have h4 : 26 * p (v r₀) + 24 * q (v r₀) = 0 := by
    have h5 := h2.2.1
    rw [h0] at h5
    linear_combination h5
  have hq0 : q (v r₀) ≠ 0 := fun h5 => h2.1.elim (fun h6 => h6 (by
    rw [h5, mul_zero, add_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left (by norm_num))) fun h6 => h6 h5
  -- both coordinates of the plane are stationary
  have h5 : HasDerivAt (fun z => coords false (e.symm z)) 0 z₀ := by
    have h6 := (hp.fun_div hq (by rwa [he])).prodMk
      (((((hm 0).fun_mul (hm 1)).fun_mul (hm 2)).fun_mul (hm 3)).fun_div (hq.fun_pow 3)
        (pow_ne_zero 3 (by rwa [he])))
    refine (h6.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [he]
      refine Prod.ext (div_eq_zero_iff.2 (Or.inl ?_)) (div_eq_zero_iff.2 (Or.inl ?_))
      · linear_combination q (v r₀) / 26 * h3 - q' / 26 * h4
      · rw [h0, hD]
        ring
    · filter_upwards [hev, (hq.continuousAt.eventually_ne (by rwa [he]))] with z hz hz'
      have h7 := hpq hz
      rw [(coords_of_eq_enc h7.1 h7.2.2).2.2.1 hz', Fin.prod_univ_four]
  have h6 := (coords_of_eq_enc h2.1 h2.2.2).1.2 hq0
  exact deriv_coords_ne_zero (chart_mem_atlas ℂ r₀) hz₀ (he.symm ▸ h6) h5.deriv

/-- The direction of a square is minus one where the real part of its root vanishes. -/
theorem sq_div_norm_eq_neg_one_iff {z : ℂ} (hz : z ≠ 0) : z ^ 2 / ‖z ^ 2‖ = -1 ↔ z.re = 0 := by
  have h1 : (‖z ^ 2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (pow_ne_zero 2 hz))
  have h2 : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h3 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [div_eq_iff h1, Complex.ext_iff]
  constructor
  · rintro ⟨h4, -⟩
    rw [h3, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_re, h2] at h4
    nlinarith
  · intro h4
    rw [h3, neg_one_mul, ← Complex.ofReal_neg, Complex.ofReal_re, Complex.ofReal_im, h2, sq z,
      Complex.mul_im, h4]
    constructor <;> ring

/-- The real parts of the two functions of the roots both vanish only where the third root does. -/
theorem IsCurveLift.liftFun_re_eq_zero_iff {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v) :
    (liftFun v 0).re = 0 ∧ (liftFun v 1).re = 0 ↔ v 2 = 0 := by
  have hN := h.liftSize_pos.ne'
  have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := (Fin.sum_univ_three _).symm.trans h.sum_sq
  simp only [liftFun, Matrix.cons_val, div_eq_zero_iff, hN, or_false]
  refine ⟨fun ⟨h2, h3⟩ => ?_, fun h0 => by simp [h0]⟩
  have real : ∀ {z : ℂ}, z.im = 0 → z = z.re := fun hz => Complex.ext rfl (by simpa using hz)
  have h4 : v 0 * conj (v 2) = (v 2 * conj (v 0)).re := by
    have h5 := congrArg conj (real h2)
    rwa [map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm] at h5
  have h5 : (((v 2 * conj (v 0)).re ^ 2 + (v 1 * conj (v 2)).re ^ 2 +
      Complex.normSq (v 2) ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [← h4, ← real h3, ← Complex.mul_conj]
    linear_combination conj (v 2) ^ 2 * h1
  have h6 := Complex.ofReal_eq_zero.1 h5
  have h7 : Complex.normSq (v 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v 2 * conj (v 0)).re, sq_nonneg (v 1 * conj (v 2)).re,
      sq_nonneg (Complex.normSq (v 2))]
  exact Complex.normSq_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7)

/-- The imaginary part of the direction of the square of a number. -/
theorem sq_div_norm_im (z : ℂ) : (z ^ 2 / ‖z ^ 2‖).im = 2 * z.re * z.im / ‖z‖ ^ 2 := by
  rw [Complex.div_ofReal_im, norm_pow, sq z, Complex.mul_im]
  ring

/-- **The differentials of the directions** of the two functions of the roots at a zero of the third
root. -/
theorem exists_hasFDerivAt_direction {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v)
    (h0 : v 2 = 0) : ∃ Φ : (Fin 4 → ℂ) →L[ℝ] ℝ × ℝ, HasFDerivAt (fun v => ((liftFun v 0 ^ 2 /
      ‖liftFun v 0 ^ 2‖).im, (liftFun v 1 ^ 2 / ‖liftFun v 1 ^ 2‖).im)) Φ v ∧
      ∀ b, ∃ c : ℂ, ∀ w : Fin 4 → ℂ, w 2 = c → Φ w = b := by
  let k : Fin 2 → (Fin 4 → ℂ) → ℂ := fun i w =>
    ((2 * (liftFun w i).im * (‖liftFun w i‖ ^ 2 * liftSize w)⁻¹ : ℝ) : ℂ) *
      ![conj (w 0), -conj (w 1)] i
  have hk : ∀ i w, (liftFun w i ^ 2 / ‖liftFun w i ^ 2‖).im = (w 2 * k i w).im := fun i w => by
    have h1 : (liftFun w i).re = (w 2 * ![conj (w 0), -conj (w 1)] i).im / liftSize w := by
      fin_cases i
      · rfl
      · simp only [liftFun]
        simp
        ring
    simp only [k]
    rw [sq_div_norm_im, h1, mul_left_comm, Complex.im_ofReal_mul]
    ring
  have hN := h.liftSize_pos.ne'
  have hL : ∀ i, DifferentiableAt ℝ (fun w => liftFun w i) v := fun i =>
    (contDiffAt_liftFun hN i).differentiableAt (by simp)
  have hkd : ∀ i, DifferentiableAt ℝ (k i) v := fun i => by
    have h1 : DifferentiableAt ℝ (fun w : Fin 4 → ℂ => ![conj (w 0), -conj (w 1)] i) v := by
      fin_cases i
      · exact (Complex.conjCLE.differentiable.comp (differentiable_apply 0)) v
      · exact (Complex.conjCLE.differentiable.comp (differentiable_apply 1)).neg v
    have hc : ∀ m, DifferentiableAt ℝ (fun w : Fin 4 → ℂ => w m) v := fun m =>
      differentiableAt_apply m v
    have h2 : DifferentiableAt ℝ liftSize v :=
      (((hc 0).norm_sq ℝ).add ((hc 1).norm_sq ℝ)).add ((hc 2).norm_sq ℝ)
    have h3 := (((hL i).norm_sq ℝ).fun_mul h2).fun_inv
      (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (h.liftFun_ne_zero i))) hN)
    exact (Complex.ofRealCLM.differentiableAt.comp v
      (((Complex.imCLM.differentiableAt.comp v (hL i)).const_mul 2).fun_mul h3)).fun_mul h1
  have hk' : ∀ i, HasFDerivAt (fun w => w 2 * k i w)
      (k i v • (ContinuousLinearMap.proj 2 : (Fin 4 → ℂ) →L[ℝ] ℂ)) v := fun i => by
    refine ((ContinuousLinearMap.proj 2 : (Fin 4 → ℂ) →L[ℝ] ℂ).hasFDerivAt.mul
      (hkd i).hasFDerivAt).congr_fderiv ?_
    ext w
    simp [h0]
  have hΦ := (Complex.imCLM.hasFDerivAt.comp v (hk' 0)).prodMk
    (Complex.imCLM.hasFDerivAt.comp v (hk' 1))
  refine ⟨_, hΦ.congr_of_eventuallyEq (.of_forall fun w => Prod.ext (hk 0 w) (hk 1 w)),
    fun b => ?_⟩
  -- the first two roots differ by a quarter turn
  have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := (Fin.sum_univ_three _).symm.trans h.sum_sq
  obtain ⟨ε, hε, h2⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ -conj (v 1) = ε * (Complex.I * conj (v 0)) := by
    have h3 : v 1 ^ 2 = (Complex.I * v 0) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      rw [h0] at h1
      linear_combination h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact ⟨1, one_ne_zero, by simp [h4]⟩
    · exact ⟨-1, by norm_num, by simp [h4]⟩
  have h3 : conj (v 0) ≠ 0 := fun h4 => by
    rw [h4, mul_zero, mul_zero, neg_eq_zero, map_eq_zero] at h2
    rw [map_eq_zero] at h4
    exact hN (by simp [liftSize, h0, h2, h4])
  have hm : ∀ i, 2 * (liftFun v i).im * (‖liftFun v i‖ ^ 2 * liftSize v)⁻¹ ≠ 0 := fun i => by
    have h4 := h.liftFun_re_eq_zero_iff.2 h0
    have h5 : (liftFun v i).re = 0 := by fin_cases i <;> simp [h4]
    exact mul_ne_zero (mul_ne_zero two_ne_zero fun h6 => h.liftFun_ne_zero i (Complex.ext h5 h6))
      (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (h.liftFun_ne_zero i))) hN))
  set m : Fin 2 → ℝ := fun i => 2 * (liftFun v i).im * (‖liftFun v i‖ ^ 2 * liftSize v)⁻¹
  have hm0 := hm 0
  have hm1 := hm 1
  have k0 : k 0 v = m 0 * conj (v 0) := rfl
  have k1 : k 1 v = m 1 * (ε * (Complex.I * conj (v 0))) := congrArg ((m 1 : ℂ) * ·) h2
  refine ⟨⟨b.2 / (m 1 * ε), b.1 / m 0⟩ / conj (v 0), fun w hw => Prod.ext ?_ ?_⟩
  · show (k 0 v * w 2).im = b.1
    rw [k0, hw, mul_assoc, mul_div_cancel₀ _ h3, Complex.im_ofReal_mul, mul_div_cancel₀ _ hm0]
  · show (k 1 v * w 2).im = b.2
    rw [k1, hw, show ∀ a b c d z : ℂ, a * (b * (c * d)) * z = a * (b * (c * (d * z))) from
      fun a b c d z => by ring, mul_div_cancel₀ _ h3, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.I_mul_im, ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hm1 hε)]

/-- The directions of the two functions on the curve. -/
def curveDirection (i : Fin 2) (r : Curve 2) : ℂ := curveFun i r / ‖curveFun i r‖

theorem norm_curveDirection (i : Fin 2) (r : Curve 2) : ‖curveDirection i r‖ = 1 := by
  rw [curveDirection, norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 (curveRoots.ne_zero i r))

theorem contMDiff_curveDirection (i : Fin 2) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (curveDirection i) := fun r => by
  have h0 : curveFun i r ≠ 0 := curveRoots.ne_zero i r
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) (curveFun i r) :=
    ((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul contDiffAt_id
  refine (h1.contMDiffAt.comp r (contMDiff_curveFun i r)).congr_of_eventuallyEq (.of_forall ?_)
  intro r
  rw [curveDirection, Function.comp_apply, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- The third root vanishes at one point of the curve. -/
theorem exists_root_eq_zero_iff : ∃ r₀ : Curve 2, ∀ r v, IsCurveLift r v → (v 2 = 0 ↔ r = r₀) := by
  have h0 : curveFactor (-12) 13 2 = 0 := by
    show -(26 * (-12) + 24 * 13 : ℂ) = 0
    norm_num
  let r₀ : Curve 2 := ⟨enc 2 (-12) 13 0, -12, 13, 0, Or.inr (by norm_num), by
    rw [← prod_curveFactor, Finset.prod_eq_zero (Finset.mem_univ 2) h0, zero_pow two_ne_zero], rfl⟩
  have hr₀ : val r₀ = enc 2 (-12) 13 0 := rfl
  refine ⟨r₀, fun r v ⟨p, q, hpq, hv, hr⟩ => ⟨fun h1 => ?_, ?_⟩⟩
  · have h2 : -(26 * p + 24 * q) = 0 := (hv 2).symm.trans (by rw [h1, zero_pow two_ne_zero])
    have hq : q / 13 ≠ 0 := fun hq => by
      have hq' : q = 0 := (div_eq_zero_iff.1 hq).resolve_right (by norm_num)
      refine hpq.elim (fun hp => hp ?_) fun h => h hq'
      rw [hq'] at h2
      linear_combination -h2 / 26
    refine val_injective ?_
    rw [hr, hr₀, ← enc_mul hq (-12) 13 0, Finset.prod_eq_zero (Finset.mem_univ 2) h1, mul_zero]
    congr 1
    · linear_combination -h2 / 26
    · ring
  · rintro rfl
    have h1 := coords_of_eq_enc hpq hr
    have h2 := coords_of_eq_enc (Or.inr (by norm_num)) hr₀
    have hq := h1.1.1 (h2.1.2 (by norm_num))
    have h3 := congrArg Prod.fst ((h1.2.2.1 hq).symm.trans (h2.2.2.1 (by norm_num)))
    have h4 : p = -12 / 13 * q := (div_eq_iff hq).1 h3
    refine pow_eq_zero_iff two_ne_zero |>.1 ((hv 2).trans ?_)
    show -(26 * p + 24 * q) = 0
    rw [h4]
    ring

/-- **The common negative point**: the two functions on the curve are both negative at one point
only, and there the differentials of their directions are independent. -/
theorem isCrossedPair_curveDirection :
    IsCrossedPair 𝓘(ℝ, ℂ) (curveDirection 0) (curveDirection 1) := by
  obtain ⟨r₀, h0⟩ := exists_root_eq_zero_iff
  refine ⟨contMDiff_curveDirection 0, norm_curveDirection 0, contMDiff_curveDirection 1,
    norm_curveDirection 1, r₀, fun r => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := IsCurveLift.exists_eq r
    rw [← h0 r v hv, ← hv.liftFun_re_eq_zero_iff, curveDirection, curveDirection, hv.curveFun_eq,
      hv.curveFun_eq, sq_div_norm_eq_neg_one_iff (hv.liftFun_ne_zero 0),
      sq_div_norm_eq_neg_one_iff (hv.liftFun_ne_zero 1)]
  · obtain ⟨v, hv, hr⟩ := exists_isCurveLift r₀
    have h1 := (h0 r₀ _ hr.self_of_nhds).2 rfl
    obtain ⟨Φ, hΦ, hb⟩ := exists_hasFDerivAt_direction hr.self_of_nhds h1
    have h2 := ((contMDiffAt_restrictScalars hv).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (hΦ.hasMFDerivAt.comp r₀ h2).congr_of_eventuallyEq
      (f₁ := fun r => ((curveDirection 0 r).im, (curveDirection 1 r).im)) (hr.mono fun r hr => by
        simp only [curveDirection, hr.curveFun_eq]
        rfl)
    rw [h3.mfderiv]
    intro b
    obtain ⟨c, hc⟩ := hb b
    have h4 : ∀ m, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun r => v r m) r₀ := fun m =>
      (contMDiffAt_pi_space.1 hv m).mdifferentiableAt (by simp)
    let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun r => v r 2) r₀
    have hL : L 1 ≠ 0 := fun hL => mfderiv_root_ne_zero h4 hr h1 (ContinuousLinearMap.ext_ring hL)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun r => v r 2) r₀ (L.restrictScalars ℝ) :=
      ⟨(h4 2).hasMFDerivAt.1, (h4 2).hasMFDerivAt.2.restrictScalars ℝ⟩
    have h6 := hasMFDerivAt_unique ((ContinuousLinearMap.proj 2 :
      (Fin 4 → ℂ) →L[ℝ] ℂ).hasMFDerivAt.comp r₀ h2) h5
    refine ⟨(c / L 1 : ℂ), hc _ ((DFunLike.congr_fun h6 (c / L 1 : ℂ)).trans ?_)⟩
    have h7 : L (c / L 1) = c / L 1 * L 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact h7.trans (div_mul_cancel₀ _ hL)

end FurtherProofs.PropertyP
