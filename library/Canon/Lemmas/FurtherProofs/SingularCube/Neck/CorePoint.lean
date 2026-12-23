/-
Coordinates of a solid torus along a tongue, which reach its core.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Coordinates which reach the core

The coordinates of a solid torus along the tongue are given by an exponential map, so they do not
reach the core.  They are changed inside of the solid torus so that they do.

## Main definitions

* `FurtherProofs.SingularCube.coreMap`: the exponential map of a strip, changed far left.
* `FurtherProofs.SingularCube.corePoint`: the coordinates.

## Main results

* `FurtherProofs.SingularCube.injOn_corePoint`,
  `FurtherProofs.SingularCube.isLocalDiffeomorphAt_corePoint`: they are an open embedding.
* `FurtherProofs.SingularCube.corePoint_eq_tonguePoint`: outside of the solid torus they are those
  of the tongue.
-/

open scoped ContDiff
open Function Manifold Real Set

noncomputable section

namespace FurtherProofs.SingularCube

/-- The exponential map of a strip, changed far left so that it reaches zero. -/
def coreMap (z : ℂ) : ℂ := Complex.exp z - (exp (-2) * smoothTransition (-1 - z.re) : ℝ)

theorem coreMap_of_le {z : ℂ} (h : -1 ≤ z.re) : coreMap z = Complex.exp z := by
  rw [coreMap, smoothTransition.zero_of_nonpos (by linarith), mul_zero, Complex.ofReal_zero,
    sub_zero]

theorem norm_coreMap_le {z : ℂ} (h : z.re ≤ -1) : ‖coreMap z‖ ≤ exp (-1) + exp (-2) := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_exp]
    exact exp_le_exp.2 h
  · rw [Complex.norm_real, norm_of_nonneg (mul_nonneg (exp_nonneg _) (smoothTransition.nonneg _))]
    exact mul_le_of_le_one_right (exp_nonneg _) (smoothTransition.le_one _)

theorem coreMap_re (z : ℂ) : (coreMap z).re =
    exp z.re * cos z.im - exp (-2) * smoothTransition (-1 - z.re) := by
  rw [coreMap, Complex.sub_re, Complex.ofReal_re, Complex.exp_re]

theorem coreMap_im (z : ℂ) : (coreMap z).im = exp z.re * sin z.im := by
  rw [coreMap, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.exp_im]

/-- The values which are not positive. -/
theorem re_le_of_coreMap_eq {z : ℂ} {r : ℝ} (hz : |z.im| < π) (hr : 0 ≤ r) (h : coreMap z = -r) :
    z.im = 0 ∧ z.re ≤ -2 := by
  have h1 : exp z.re * sin z.im = 0 := by
    rw [← coreMap_im, h, ← Complex.ofReal_neg, Complex.ofReal_im]
  have h2 : z.im = 0 := (sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hz).1 (abs_lt.1 hz).2).1
    ((mul_eq_zero.1 h1).resolve_left (exp_pos _).ne')
  refine ⟨h2, ?_⟩
  have h3 := coreMap_re z
  rw [h, ← Complex.ofReal_neg, Complex.ofReal_re, h2, cos_zero, mul_one] at h3
  rw [← exp_le_exp]
  nlinarith [smoothTransition.le_one (-1 - z.re), exp_pos (-2)]

theorem coreMap_eq_zero_iff {z : ℂ} (hz : |z.im| < π) : coreMap z = 0 ↔ z.re = -2 ∧ z.im = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := re_le_of_coreMap_eq (r := 0) hz le_rfl (by simpa using h)
    have h3 := coreMap_re z
    rw [h, Complex.zero_re, h1, cos_zero, mul_one, smoothTransition.one_of_one_le (by linarith),
      mul_one, eq_comm, sub_eq_zero, exp_eq_exp] at h3
    exact ⟨h3, h1⟩
  · rintro ⟨h1, h2⟩
    refine Complex.ext ?_ ?_
    · rw [coreMap_re, h1, h2, smoothTransition.one_of_one_le (by norm_num), cos_zero, sub_self,
        Complex.zero_re]
    · rw [coreMap_im, h2, sin_zero, mul_zero, Complex.zero_im]

/-- The map is injective on a strip. -/
theorem injOn_coreMap : InjOn coreMap {z | |z.im| < π / 2} := by
  have h0 {z w : ℂ} (hz : |z.im| < π / 2) (hw : |w.im| < π / 2) (h : coreMap z = coreMap w) :
      w.re ≤ z.re := by
    by_contra! h1
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    rw [coreMap_re, coreMap_re] at h2
    rw [coreMap_im, coreMap_im] at h3
    have h4 := mul_le_mul_of_nonneg_left (smoothTransition.monotone
      (show -1 - w.re ≤ -1 - z.re by linarith)) (exp_nonneg (-2))
    have h5 := pow_le_pow_left₀ (mul_pos (exp_pos w.re) (cos_pos_of_mem_Ioo (abs_lt.1 hw))).le
      (show _ ≤ exp z.re * cos z.im by linarith) 2
    have h6 := pow_lt_pow_left₀ (exp_lt_exp.2 h1) (exp_nonneg _) two_ne_zero
    have h7 := congrArg (· ^ 2) h3
    simp only [mul_pow, sin_sq] at h5 h7
    linarith
  intro z hz w hw h
  have h1 := (h0 hw hz h.symm).antisymm (h0 hz hw h)
  refine Complex.ext h1 (injOn_sin (Ioo_subset_Icc_self (abs_lt.1 hz))
    (Ioo_subset_Icc_self (abs_lt.1 hw)) ?_)
  have h2 := congrArg Complex.im h
  rw [coreMap_im, coreMap_im, h1] at h2
  exact mul_left_cancel₀ (exp_pos _).ne' h2

theorem contDiff_coreMap : ContDiff ℝ ∞ coreMap :=
  Complex.contDiff_exp.sub (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub Complex.reCLM.contDiff))))

/-- The map is a local diffeomorphism on the strip. -/
theorem isLocalDiffeomorphAt_coreMap {z : ℂ} (hz : |z.im| < π / 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ coreMap z := by
  have h1 : HasDerivAt (fun x => exp (-2) * smoothTransition (-1 - x))
      (-(exp (-2) * deriv smoothTransition (-1 - z.re))) z.re := by
    have h1 := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (-1 - z.re)).hasDerivAt.comp z.re ((hasDerivAt_id z.re).const_sub (-1))
    exact (h1.const_mul (exp (-2))).congr_deriv (by ring)
  set c := exp (-2) * deriv smoothTransition (-1 - z.re)
  have hc : 0 ≤ c := mul_nonneg (exp_nonneg _) smoothTransition.monotone.deriv_nonneg
  obtain ⟨D, h2, h3⟩ : ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt coreMap D z ∧
      ∀ v, D v = Complex.exp z * v + (c * v.re : ℝ) :=
    ⟨_, (Complex.hasDerivAt_exp z).complexToReal_fderiv.sub (Complex.ofRealCLM.hasFDerivAt.comp z
      (h1.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)), fun v => by simp [mul_comm]⟩
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun w => contDiff_coreMap.contDiffAt) h2 ?_
  have h4 : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [h3] at hv
    have h5 : v = -(c * v.re : ℝ) * Complex.exp (-z) := by
      rw [Complex.exp_neg, ← eq_neg_of_add_eq_zero_left hv]
      field_simp
    have h6 : v.re = -(c * v.re) * (exp (-z.re) * cos z.im) := by
      have h6 := congrArg Complex.re h5
      rwa [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_re,
        Complex.neg_im, cos_neg] at h6
    have h7 : v.re = 0 := by
      have h8 := mul_nonneg hc (mul_pos (exp_pos (-z.re)) (cos_pos_of_mem_Ioo (abs_lt.1 hz))).le
      nlinarith
    rw [h5, h7, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul]
  exact ⟨h4, (LinearMap.injective_iff_surjective (f := (D : ℂ →ₗ[ℝ] ℂ))).1 h4⟩

/-- Coordinates of the solid torus along the tongue, which reach the core. -/
def corePoint (ε : ℝ) (p : ℝ × ℂ) : Circle × ℂ :=
  (Circle.exp (ε * p.1), -Complex.exp (1 / 2) * coreMap (ε * p.2))

variable {ε : ℝ} {p q : ℝ × ℂ}

/-- Off the core these are the coordinates of the tongue. -/
theorem corePoint_eq_tonguePoint (h : -1 ≤ ε * p.2.re) :
    corePoint ε p = tonguePoint ε !₂[p.1, p.2.re, p.2.im] := by
  refine Prod.ext rfl ?_
  have h1 : coreMap (ε * p.2) = Complex.exp (ε * p.2) := coreMap_of_le (by simpa using h)
  have h2 : (p.2.re : ℂ) + p.2.im * Complex.I = p.2 := Complex.re_add_im p.2
  simp [corePoint, tonguePoint, h1, h2, Complex.exp_add]

theorem norm_corePoint_lt (h : ε * p.2.re ≤ -1) : ‖(corePoint ε p).2‖ < 9 / 10 := by
  have h1 : ‖coreMap (ε * p.2)‖ ≤ exp (-1) + exp (-2) := norm_coreMap_le (by simpa using h)
  have h2 : ‖-Complex.exp (1 / 2)‖ = exp (1 / 2) := by
    rw [norm_neg, Complex.norm_exp]
    norm_num
  rw [corePoint, norm_mul, h2]
  refine (mul_le_mul_of_nonneg_left h1 (exp_nonneg _)).trans_lt ?_
  have h3 : exp (-(1 / 2)) ≤ 8 / 13 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by norm_num))
    norm_num
  have h4 : exp (1 / 2) * (exp (-1) + exp (-2)) = exp (-(1 / 2)) + exp (-(1 / 2)) ^ 3 := by
    rw [mul_add, ← exp_add, ← exp_add, ← exp_nat_mul]
    norm_num
  rw [h4]
  linarith [pow_le_pow_left₀ (exp_nonneg _) h3 3]

theorem continuous_corePoint (ε : ℝ) : Continuous (corePoint ε) :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
    (continuous_const.mul (contDiff_coreMap.continuous.comp (continuous_const.mul continuous_snd)))

/-- The radius which leaves the core opposite to the tongue. -/
theorem im_eq_zero_of_corePoint_eq (hε : 0 < ε) (hp : |ε * p.2.im| < π) {r : ℝ} (hr : 0 ≤ r)
    (h : (corePoint ε p).2 = r) : p.2.im = 0 ∧ p.2.re ≤ -(2 / ε) := by
  have h1 : coreMap (ε * p.2) = -(exp (-(1 / 2)) * r : ℝ) := by
    rw [Complex.ofReal_mul, ← h, corePoint, Complex.ofReal_exp, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← Complex.exp_add]
    norm_num
  obtain ⟨h2, h3⟩ := re_le_of_coreMap_eq (by simpa using hp) (by positivity) h1
  rw [Complex.re_ofReal_mul] at h3
  rw [Complex.im_ofReal_mul] at h2
  exact ⟨(mul_eq_zero.1 h2).resolve_left hε.ne', by rwa [← neg_div, le_div_iff₀' hε]⟩

/-- The core. -/
theorem corePoint_eq_zero_iff (hε : 0 < ε) (hp : |ε * p.2.im| < π) :
    (corePoint ε p).2 = 0 ↔ p.2 = -(2 / ε : ℝ) := by
  rw [corePoint, mul_eq_zero, or_iff_right (neg_ne_zero.2 (Complex.exp_ne_zero _)),
    coreMap_eq_zero_iff (by simpa using hp), Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    mul_eq_zero, or_iff_right hε.ne', Complex.ext_iff, ← Complex.ofReal_neg, Complex.ofReal_re,
    Complex.ofReal_im, ← neg_div, eq_div_iff hε.ne', mul_comm]

theorem isLocalDiffeomorphAt_corePoint (hε : ε ≠ 0) (h : |ε * p.2.im| < π / 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (corePoint ε) p := by
  have h1 (c : ℂ) (hc : c ≠ 0) : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c * ·) := fun z =>
    isLocalDiffeomorphAt_of_analyticAt (analyticAt_const.mul analyticAt_id)
      ((((hasDerivAt_id z).const_mul c).deriv.trans (mul_one c)).trans_ne hc)
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ coreMap (ε * p.2) :=
    isLocalDiffeomorphAt_coreMap (by simpa using h)
  have h3 := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ
    (h1 ε (by simpa using hε) p.2) h2) (h1 (-Complex.exp (1 / 2)) (by simp) _)
  have h4 := (isLocalDiffeomorph_circleExp_mul (n := ∞) hε p.1).prodMap h3
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h4
  exact h4

theorem injOn_corePoint (hε : 0 < ε) :
    InjOn (corePoint ε) {p | |ε * p.1| < π ∧ |ε * p.2.im| < π / 2} := fun p hp q hq h => by
  have h1 : ε * p.1 = ε * q.1 := by
    have h1 := congrArg (fun x : Circle × ℂ => Complex.arg x.1) h
    have h2 := abs_lt.1 hp.1
    have h3 := abs_lt.1 hq.1
    simpa only [corePoint, Circle.arg_exp h2.1 h2.2.le, Circle.arg_exp h3.1 h3.2.le] using h1
  have h2 : (ε : ℂ) * p.2 = ε * q.2 := injOn_coreMap (by simpa using hp.2) (by simpa using hq.2)
    (mul_left_cancel₀ (neg_ne_zero.2 (Complex.exp_ne_zero _)) (congrArg Prod.snd h))
  exact Prod.ext (mul_left_cancel₀ hε.ne' h1) (mul_left_cancel₀ (by simpa using hε.ne') h2)

end FurtherProofs.SingularCube
