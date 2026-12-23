/-
A family of maps of the circle to itself of degree one.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The maps of the circle that turn near one

For real `p` and `0 < c` let `cutMap p c` be the automorphism of the unit disc that keeps `1` and
carries `-1` to `-(1 + ip) / (1 - ip)`.  For small `c` it turns once near `1` and is almost constant
elsewhere, and `cutMap 0 1` is the identity.  In terms of `g = |z - 1|²` and `y = Im z` its value
lies below the real axis exactly if `2 c y < p g`.

## Main definitions and results

* `FurtherProofs.PropertyP.cutMap`
* `FurtherProofs.PropertyP.im_cutMap`, `FurtherProofs.PropertyP.re_cutMap`
* `FurtherProofs.PropertyP.im_conj_mul_cutMap`: the rate at which its value turns.
-/

noncomputable section

open Complex
open scoped ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {p c : ℝ} {z : ℂ}

/-- A number whose square has the angle of `cutMap p c z` plus that of `z`. -/
def cutRoot (p c : ℝ) (z : ℂ) : ℂ := (1 + p * I) * (z - 1) + c * (z + 1)

/-- The automorphism of the disc that keeps `1` and carries `-1` to `-(1 + ip) / (1 - ip)`, on the
circle. -/
def cutMap (p c : ℝ) (z : ℂ) : ℂ := cutRoot p c z ^ 2 * conj z / normSq (cutRoot p c z)

private theorem re_sq_add (hz : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]

/-- The square of the norm of the root. -/
theorem normSq_cutRoot (hz : ‖z‖ = 1) : normSq (cutRoot p c z) =
    normSq (z - 1) + (p ^ 2 * normSq (z - 1) - 4 * p * c * z.im + 2 * c ^ 2 * (1 + z.re)) := by
  simp only [cutRoot, normSq_apply, add_re, mul_re, sub_re, one_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, one_im, mul_im, zero_add, sub_im,
    sub_zero, zero_mul]
  linear_combination (2 * c + c ^ 2) * re_sq_add hz

/-- On the circle the root does not vanish. -/
theorem cutRoot_ne_zero (hc : 0 < c) (hz : ‖z‖ = 1) : cutRoot p c z ≠ 0 := by
  intro h
  have h1 : (cutRoot p c z * conj (z - 1)).re = normSq (z - 1) := by
    simp only [cutRoot, normSq_apply, add_re, mul_re, sub_re, one_re, ofReal_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, one_im, mul_im, zero_add, sub_im,
      sub_zero, zero_mul, conj_re, conj_im]
    linear_combination c * re_sq_add hz
  rw [h, zero_mul, zero_re] at h1
  rw [sub_eq_zero.1 (normSq_eq_zero.1 h1.symm)] at h
  simp only [cutRoot, sub_self, mul_zero, zero_add, mul_eq_zero, ofReal_eq_zero] at h
  norm_num [hc.ne'] at h

/-- The square of the norm of the root is positive. -/
theorem normSq_cutRoot_pos (hc : 0 < c) (hz : ‖z‖ = 1) : 0 < normSq (cutRoot p c z) :=
  normSq_pos.2 (cutRoot_ne_zero hc hz)

/-- The values have norm one. -/
theorem norm_cutMap (hc : 0 < c) (hz : ‖z‖ = 1) : ‖cutMap p c z‖ = 1 := by
  have h := normSq_cutRoot_pos (p := p) hc hz
  rw [cutMap, norm_div, norm_mul, norm_pow, norm_conj, hz, mul_one, norm_real,
    Real.norm_of_nonneg h.le, ← normSq_eq_norm_sq, div_self h.ne']

/-- The identity is one of the maps. -/
theorem cutMap_zero_one (hz : ‖z‖ = 1) : cutMap 0 1 z = z := by
  have h0 : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  have h1 : cutRoot 0 1 z = 2 * z := by simp [cutRoot]; ring
  rw [cutMap, h1, normSq_mul, normSq_eq_norm_sq z, hz]
  have h2 : normSq (2 : ℂ) = 4 := by rw [normSq_ofNat]; norm_num
  rw [h2]
  push_cast
  linear_combination z * h0

/-- The imaginary part of the value. -/
theorem im_cutMap (hz : ‖z‖ = 1) : (cutMap p c z).im =
    (4 * c * z.im - 2 * p * normSq (z - 1)) / normSq (cutRoot p c z) := by
  rw [cutMap, div_ofReal_im]
  congr 1
  simp only [cutRoot, normSq_apply, add_re, mul_re, sub_re, one_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, one_im, mul_im, zero_add, sub_im,
    sub_zero, zero_mul, conj_re, conj_im, pow_two]
  linear_combination (2 * c * p * z.re + 2 * c * z.im + c ^ 2 * z.im - 2 * p + 2 * p * z.re -
    p ^ 2 * z.im + z.im) * re_sq_add hz

/-- The real part of the value. -/
theorem re_cutMap (hz : ‖z‖ = 1) : (cutMap p c z).re =
    (-normSq (z - 1) + (p ^ 2 * normSq (z - 1) - 4 * p * c * z.im + 2 * c ^ 2 * (1 + z.re))) /
      normSq (cutRoot p c z) := by
  rw [cutMap, div_ofReal_re]
  congr 1
  simp only [cutRoot, normSq_apply, add_re, mul_re, sub_re, one_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, one_im, mul_im, zero_add, sub_im,
    sub_zero, zero_mul, conj_re, conj_im, pow_two]
  linear_combination (-1 - 2 * c * p * z.im + 2 * c * z.re + 2 * c ^ 2 + c ^ 2 * z.re -
    2 * p * z.im + p ^ 2 - p ^ 2 * z.re + z.re) * re_sq_add hz

/-- The root is a smooth function of all its variables. -/
theorem contDiff_cutRoot : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => cutRoot q.1 q.2.1 q.2.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1 : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const.add (h1.mul contDiff_const)).mul (h3.sub contDiff_const)).add
    (h2.mul (h3.add contDiff_const))

/-- On the circle the map is a smooth function of all its variables. -/
theorem contDiffAt_cutMap (hc : 0 < c) (hz : ‖z‖ = 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2) (p, c, z) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => conj q.2.2 :=
    conjCLE.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (normSq (cutRoot q.1 q.2.1 q.2.2) : ℂ) := by
    simp_rw [normSq_apply]
    have hr := reCLM.contDiff.comp contDiff_cutRoot
    have hi := imCLM.contDiff.comp contDiff_cutRoot
    exact ofRealCLM.contDiff.comp ((hr.mul hr).add (hi.mul hi))
  simp only [cutMap, div_eq_mul_inv]
  exact ((contDiff_cutRoot.pow 2).mul h1).contDiffAt.mul (ContDiffAt.inv h2.contDiffAt
    (ofReal_ne_zero.2 (normSq_cutRoot_pos hc hz).ne'))

/-- The rate at which the value turns when the parameters change and the argument turns. -/
theorem im_conj_mul_cutMap (hc : 0 < c) (hz : ‖z‖ = 1) (p' c' τ : ℝ) :
    (conj (cutMap p c z) * fderiv ℝ (fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2) (p, c, z)
      (p', c', τ * I * z)).im =
      (4 * c * τ - 4 * z.im * c' + 2 * normSq (z - 1) * p') / normSq (cutRoot p c z) := by
  have hn := normSq_cutRoot_pos (p := p) hc hz
  have hp : HasDerivAt (fun t : ℝ => ((p + t * p' : ℝ) : ℂ)) p' 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const p').const_add p).ofReal_comp
  have hcd : HasDerivAt (fun t : ℝ => ((c + t * c' : ℝ) : ℂ)) c' 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const c').const_add c).ofReal_comp
  have hzd : HasDerivAt (fun t : ℝ => z + t * (τ * I * z)) (τ * I * z) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const (τ * I * z)).const_add z
  have hzc : HasDerivAt (fun t : ℝ => conj (z + t * (τ * I * z))) (conj (τ * I * z)) 0 :=
    conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hzd
  obtain ⟨w', hw', h1⟩ : ∃ w' : ℂ, w' = p' * I * (z - 1) + (1 + p * I) * (τ * I * z) +
      (c' * (z + 1) + c * (τ * I * z)) ∧ HasDerivAt (fun t : ℝ =>
        cutRoot (p + t * p') (c + t * c') (z + t * (τ * I * z))) w' 0 := by
    refine ⟨_, rfl, ?_⟩
    have h := (((hp.mul_const I).const_add 1).fun_mul (hzd.sub_const 1)).fun_add
      (hcd.fun_mul (hzd.add_const 1))
    simpa [cutRoot] using h
  have h2 : HasDerivAt (fun t : ℝ => conj (cutRoot (p + t * p') (c + t * c') (z + t * (τ * I * z))))
      (conj w') 0 := conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => cutMap (p + t * p') (c + t * c') (z + t * (τ * I * z)))
      (fderiv ℝ (fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2) (p, c, z) (p', c', τ * I * z)) 0 := by
    have h5 : HasDerivAt (fun t : ℝ => ((p + t * p', c + t * c', z + t * (τ * I * z)) : ℝ × ℝ × ℂ))
        (p', c', τ * I * z) 0 := by
      refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ hzd)
      · simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const p').const_add p
      · simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c').const_add c
    have h6 := ((contDiffAt_cutMap (p := p) hc hz).differentiableAt (by simp)).hasFDerivAt
    have h7 : ((p, c, z) : ℝ × ℝ × ℂ) =
      (p + 0 * p', c + 0 * c', z + ((0 : ℝ) : ℂ) * (τ * I * z)) := by simp
    rw [h7] at h6
    have := h6.comp_hasDerivAt (0 : ℝ) h5
    rw [← h7] at this
    exact this
  set F' := fderiv ℝ (fun q : ℝ × ℝ × ℂ => cutMap q.1 q.2.1 q.2.2) (p, c, z) (p', c', τ * I * z)
  have hq : ∀ (a b : ℝ) (x : ℂ), cutMap a b x * conj (cutRoot a b x) = cutRoot a b x * conj x := by
    intro a b x
    rcases eq_or_ne (cutRoot a b x) 0 with h0 | h0
    · simp [h0]
    · have h1 : conj (cutRoot a b x) ≠ 0 := (map_ne_zero _).2 h0
      rw [cutMap, ← mul_conj]
      field_simp
  have h4 := (h3.fun_mul h2).unique (by simpa only [hq] using h1.fun_mul hzc)
  simp only [zero_mul, add_zero, ofReal_zero] at h4
  have hzz : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  have hF : conj (cutMap p c z) * cutMap p c z = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_cutMap hc hz]; norm_num
  have hq' : conj (cutMap p c z) * cutRoot p c z = conj (cutRoot p c z) * z := by
    simpa using congrArg conj (hq p c z)
  have hzi : conj (τ * I * z) = -(τ * I * conj z) := by simp
  rw [hzi] at h4
  have h8 : conj (cutMap p c z) * F' * normSq (cutRoot p c z) =
      w' * conj (cutRoot p c z) - cutRoot p c z * conj w' - τ * I * normSq (cutRoot p c z) := by
    rw [← mul_conj]
    linear_combination (conj (cutMap p c z) * cutRoot p c z) * h4 -
      cutRoot p c z * conj w' * hF + (w' * conj z - τ * I * cutRoot p c z * conj z) * hq' +
      (w' * conj (cutRoot p c z) - τ * I * cutRoot p c z * conj (cutRoot p c z)) * hzz
  have h9 := congrArg Complex.im h8
  rw [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at h9
  rw [eq_div_iff hn.ne', h9, hw']
  simp only [cutRoot, normSq_apply, add_re, mul_re, sub_re, one_re, ofReal_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, one_im, mul_im, zero_add, sub_im,
    sub_zero, zero_mul, conj_re, conj_im]
  linear_combination (2 * c * p' + 2 * c * τ + c ^ 2 * τ - 2 * c' * p + p ^ 2 * τ + τ) *
    re_sq_add hz

/-- The root of a point next to the point itself is no negative number. -/
theorem cutRoot_mul_conj_mem_slitPlane (hc : 0 < c) (hz : ‖z‖ = 1) :
    cutRoot p c z * conj z ∈ slitPlane := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have hre : (cutRoot p c z * conj z).re = 1 + c - (1 - c) * z.re - p * z.im := by
    simp only [cutRoot, mul_re, add_re, mul_im, sub_re, sub_im, add_im, one_re, one_im, ofReal_re,
      ofReal_im, I_re, I_im, conj_re, conj_im]
    linear_combination (1 + c) * h1
  have him : (cutRoot p c z * conj z).im = p * (1 - z.re) + (1 - c) * z.im := by
    simp only [cutRoot, mul_re, add_re, mul_im, sub_re, sub_im, add_im, one_re, one_im, ofReal_re,
      ofReal_im, I_re, I_im, conj_re, conj_im]
    linear_combination p * h1
  rw [mem_slitPlane_iff, hre, him]
  by_contra! h2
  have h3 : (1 - z.re) * (1 + c - (1 - c) * z.re - p * z.im) = 2 * (1 - z.re) := by
    linear_combination (-z.im) * h2.2 + (1 - c) * h1
  rcases eq_or_ne z.re 1 with h4 | h4
  · have h5 : z.im = 0 := by
      rw [h4] at h1
      nlinarith
    rw [h4, h5] at h2
    linarith [h2.1]
  · have h5 : 0 < 1 - z.re := by
      have : z.re ≤ 1 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
      exact sub_pos.2 (this.lt_of_ne h4)
    nlinarith [h2.1]

/-- The angle by which `cutMap p c` moves a point is a continuous function of all variables. -/
theorem cutMap_eq_mul_exp (hc : 0 < c) (hz : ‖z‖ = 1) :
    cutMap p c z = z * exp ((2 * arg (cutRoot p c z * conj z) : ℝ) * I) := by
  set r := cutRoot p c z * conj z
  have hr : cutRoot p c z = r * z := by
    rw [mul_assoc, mul_comm (conj z), mul_conj, normSq_eq_norm_sq, hz]
    simp
  have h1 := norm_mul_exp_arg_mul_I r
  have h2 : (‖r‖ : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, norm_ne_zero_iff]
    exact slitPlane_ne_zero (cutRoot_mul_conj_mem_slitPlane hc hz)
  have h3 : exp ((2 * arg r : ℝ) * I) = (r / ‖r‖) ^ 2 := by
    rw [show r / ‖r‖ = exp (arg r * I) by rw [div_eq_iff h2, mul_comm, h1], ← exp_nat_mul]
    push_cast
    ring_nf
  have h4 : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  rw [cutMap, hr, h3, normSq_eq_norm_sq, norm_mul, hz, mul_one, div_pow]
  push_cast
  rw [mul_pow, ← mul_div_assoc]
  congr 1
  linear_combination r ^ 2 * z * h4

end FurtherProofs.PropertyP
