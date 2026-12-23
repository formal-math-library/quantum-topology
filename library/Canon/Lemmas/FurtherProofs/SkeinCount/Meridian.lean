/-
The linking numbers of closed curves in the thickened annulus with a meridian circle.
-/
import Canon.Lemmas.Analysis.GaussLinking.Covering
import Canon.Lemmas.Analysis.GaussLinking.HopfValue
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Knot.GaussLinking

/-!
# Winding numbers as linking numbers

A closed curve in the thickened annulus winds around the axis as often as it is linked with a large
circle through the axis which returns outside the annulus.

## Main definitions and results

* `SkeinCount.exists_log`: the logarithm of a closed curve in the punctured plane.
* `SkeinCount.meridian r`: the circle of radius `r` through the axis.
* `SkeinCount.gaussLinking_meridian`: its linking numbers.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly GaussLinking MeasureTheory
open Knot (coords3 coords3_apply)
open Complex (I)
open scoped ContDiff Real Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The integral of the logarithmic derivative of a curve is the change of its logarithm. -/
theorem integral_deriv_div_eq {s f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (h : ∀ t, Complex.exp (f t) = s t) : ∫ t in (0 : ℝ)..1, deriv s t / s t = f 1 - f 0 := by
  have h1 : ∀ t, deriv s t / s t = deriv f t := fun t => by
    have h2 : HasDerivAt s (Complex.exp (f t) * deriv f t) t := by
      rw [← show (fun t => Complex.exp (f t)) = s from funext h]
      exact ((hf.differentiable one_ne_zero t).hasDerivAt).cexp
    rw [h2.deriv, ← h t, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  simp only [h1]
  exact intervalIntegral.integral_deriv_eq_sub (fun t _ => hf.differentiable one_ne_zero t)
    ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)

/-- A smooth closed curve in the punctured plane has a smooth logarithm. The integral of the
logarithmic derivative over one period is `2πik` for an integer `k`, and the logarithm grows by this
number. -/
theorem exists_log {s : ℝ → ℂ} (hs : ContDiff ℝ ∞ s) (hp : Periodic s 1) (h0 : ∀ t, s t ≠ 0) :
    ∃ (f : ℝ → ℂ) (k : ℤ), ContDiff ℝ ∞ f ∧ (∀ t, Complex.exp (f t) = s t) ∧
      (∀ t, f (t + 1) = f t + 2 * π * I * k) ∧
      ∫ t in (0 : ℝ)..1, deriv s t / s t = 2 * π * I * k := by
  set g : ℝ → ℂ := fun t => deriv s t / s t with hg
  have hgs : ContDiff ℝ ∞ g := by
    simp only [hg, div_eq_mul_inv]
    exact (contDiff_infty_iff_deriv.1 hs).2.mul (hs.inv h0)
  set f : ℝ → ℂ := fun t => Complex.log (s 0) + ∫ x in (0 : ℝ)..t, g x with hf
  have hfd : ∀ t, HasDerivAt f (g t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hgs.continuous.intervalIntegrable _ _)
      (hgs.continuous.stronglyMeasurableAtFilter _ _) hgs.continuous.continuousAt).const_add _
  have hfs : ContDiff ℝ ∞ f := contDiff_infty_iff_deriv.2
    ⟨fun t => (hfd t).differentiableAt,
      by rwa [show deriv f = g from funext fun t => (hfd t).deriv]⟩
  have hsd : ∀ t, HasDerivAt s (deriv s t) t := fun t =>
    (hs.differentiable (by simp) t).hasDerivAt
  have hf0 : f 0 = Complex.log (s 0) := by simp [hf]
  have hexp : ∀ t, Complex.exp (f t) = s t := fun t => by
    have h1 : ∀ t, HasDerivAt (fun t => Complex.exp (-f t) * s t) 0 t := fun t => by
      refine ((hfd t).neg.cexp.mul (hsd t)).congr_deriv ?_
      rw [hg, mul_neg, neg_mul, mul_assoc, div_mul_cancel₀ _ (h0 t), neg_add_cancel]
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simp only [hf0, Complex.exp_neg, Complex.exp_log (h0 0), inv_mul_cancel₀ (h0 0)] at h2
    field_simp at h2
    exact h2.symm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp (f 1) = Complex.exp (f 0)
    by rw [hexp, hexp, ← zero_add (1 : ℝ), hp])
  have hk' : ∫ t in (0 : ℝ)..1, g t = 2 * π * I * k := by
    have h1 : f 1 = Complex.log (s 0) + ∫ x in (0 : ℝ)..1, g x := rfl
    rw [h1, hf0] at hk
    linear_combination hk
  refine ⟨f, k, hfs, hexp, fun t => ?_, hk'⟩
  have hgp : Periodic g 1 := fun t => by
    have h1 : deriv s (t + 1) = deriv s t := by
      rw [← deriv_comp_add_const, show (fun x => s (x + 1)) = s from funext hp]
    simp only [hg, h1, hp t]
  have h1 : ∫ x in (0 : ℝ)..(t + 1), g x = (∫ x in (0 : ℝ)..t, g x) + ∫ x in t..(t + 1), g x :=
    (intervalIntegral.integral_add_adjacent_intervals (hgs.continuous.intervalIntegrable _ _)
      (hgs.continuous.intervalIntegrable _ _)).symm
  have h2 : ∫ x in t..(t + 1), g x = ∫ x in (0 : ℝ)..1, g x := by
    simpa using hgp.intervalIntegral_add_eq t 0
  simp only [hf, h1, h2, hk']
  ring

/-- The circle of radius `r` in the plane of the first and third coordinate that passes through the
origin, with period `1`. -/
def meridian (r t : ℝ) : R3 :=
  !₂[r * (1 + Real.cos (2 * π * t)), 0, r * Real.sin (2 * π * t)]

/-- The circle misses the part of the thickened annulus whose heights are at most `√r`. -/
theorem meridian_ne {r : ℝ} (hr : 2 ≤ r) {p : R3} (hp : p ∈ thickening Annulus.region)
    (h : p 2 ^ 2 < r) (t : ℝ) : p ≠ meridian r t := by
  rintro rfl
  have hs := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [Annulus.mem_thickening_region] at hp
  have e : shadow (meridian r t) = ((r * (1 + Real.cos (2 * π * t)) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [shadow, meridian, -Complex.ofReal_mul, -Complex.ofReal_add]
  have hc := Real.neg_one_le_cos (2 * π * t)
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at hp
  have h2 : (r * Real.sin (2 * π * t)) ^ 2 < r := by simpa [meridian] using h
  set x := Real.cos (2 * π * t)
  set y := Real.sin (2 * π * t)
  have hx : x ≤ 0 := by nlinarith [hp.2]
  have h3 : r * y ^ 2 < 1 := by
    by_contra hle
    nlinarith [not_lt.1 hle]
  nlinarith [hp.1, mul_nonneg (sub_nonneg.2 hp.1.le) (neg_nonneg.2 hx)]

/-- The coordinates of the circle. -/
theorem coords3_meridian (r t : ℝ) : coords3 (meridian r t) =
    (r * (1 + Real.cos (2 * π * t)), 0, r * Real.sin (2 * π * t)) := by
  simp [coords3_apply, meridian]

/-- The circle is smooth in the radius and the parameter. -/
theorem contDiff_meridian : ContDiff ℝ 2 fun p : ℝ × ℝ => coords3 (meridian p.1 p.2) := by
  simp only [coords3_meridian]
  fun_prop

/-- The circle has period `1`. -/
theorem periodic_meridian (r : ℝ) : Periodic (meridian r) 1 := fun t => by
  simp [meridian, mul_add]

/-- The circle about the axis with radius `3/2`, of period `1`. -/
private def core (t : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 * Real.cos (2 * π * t), 3 / 2 * Real.sin (2 * π * t), 0)

/-- The circle about the axis is smooth. -/
private theorem contDiff_core : ContDiff ℝ 2 core := by
  unfold core
  fun_prop

/-- The circle about the axis has period `1`. -/
private theorem periodic_core : Periodic core 1 := fun t => by
  simp [core, mul_add]

/-- The two circles are disjoint. -/
private theorem meridian_ne_core {r : ℝ} (hr : 3 / 2 ≤ r) (s t : ℝ) :
    coords3 (meridian r s) ≠ core t := fun e => by
  simp only [coords3_meridian, core, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hy : Real.sin (2 * π * s) = 0 := (mul_eq_zero.1 e3).resolve_left (by linarith)
  have hy' : Real.sin (2 * π * t) = 0 := by linarith
  have hx := Real.sin_sq_add_cos_sq (2 * π * s)
  have hx' := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [hy] at hx
  rw [hy'] at hx'
  have h2 : (r * (1 + Real.cos (2 * π * s))) ^ 2 = (3 / 2) ^ 2 := by rw [e1]; nlinarith
  rcases sq_eq_one_iff.1 (show Real.cos (2 * π * s) ^ 2 = 1 by nlinarith) with h | h
  · rw [h] at h2
    nlinarith
  · rw [h] at h2
    norm_num at h2

/-- The linking number of the circle with the core of the annulus. -/
private theorem gaussLinking_core {r : ℝ} (hr : 2 ≤ r) :
    gaussLinking 1 (fun t => coords3 (meridian r t)) core = -(4 * π) := by
  have h1 : gaussLinking 1 (fun t => coords3 (meridian r t)) core =
      gaussLinking 1 (fun t => coords3 (meridian (3 / 2) t)) core :=
    gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun u t => coords3 (meridian u t))
      (c₂ := fun _ => core) contDiff_meridian (contDiff_core.comp contDiff_snd)
      (fun u t => by rw [periodic_meridian]) (fun _ => periodic_core) fun u hu s t =>
        meridian_ne_core (by rw [uIcc_of_ge (by linarith)] at hu; exact hu.1) s t
  have h3 := gaussLinking_comp_mul_left Real.two_pi_pos.ne' (2 * π)
    (fun t => (3 / 2 : ℝ) • ((1 + Real.cos t, 0, Real.sin t) : ℝ × ℝ × ℝ))
    (fun t => (3 / 2 : ℝ) • ((Real.cos t, Real.sin t, 0) : ℝ × ℝ × ℝ))
  have h4 := gaussLinking_const_smul (k := 3 / 2) (by norm_num) (2 * π)
    (fun t => ((1 + Real.cos t, 0, Real.sin t) : ℝ × ℝ × ℝ))
    (fun t => ((Real.cos t, Real.sin t, 0) : ℝ × ℝ × ℝ))
  rw [div_self Real.two_pi_pos.ne', h4, gaussLinking_symm Real.two_pi_pos.le (by fun_prop)
    (by fun_prop) fun s t => (hopf_ne t s).symm, gaussLinking_hopf_eq] at h3
  rw [h1, ← h3]
  congr 1 <;> funext t <;> simp [coords3_meridian, core]

/-- The projection of space to the plane is smooth. -/
theorem contDiff_shadow {n : WithTop ℕ∞} : ContDiff ℝ n shadow :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (show ContDiff ℝ n fun p : R3 => (p 0, p 1) by fun_prop)

/-- **A closed curve in the thickened annulus that winds `k` times around the axis has linking
number `-k` with the circle through the axis.** -/
theorem gaussLinking_meridian {c : ℝ → R3} (hc : ContDiff ℝ ∞ c) (hp : Periodic c 1)
    (hm : ∀ t, c t ∈ thickening Annulus.region) {r : ℝ} (hr : 2 ≤ r) (hh : ∀ t, c t 2 ^ 2 < r)
    {k : ℤ} (hk : ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (c t)) t / shadow (c t) =
      2 * π * I * k) :
    gaussLinking 1 (fun t => coords3 (c t)) (fun t => coords3 (meridian r t)) = -(4 * π * k) := by
  have h0 : ∀ t, shadow (c t) ≠ 0 := fun t h => by
    have := (Annulus.mem_thickening_region.1 (hm t)).1
    rw [h, norm_zero] at this
    linarith
  obtain ⟨f, k', hf, hexp, hf1, hk'⟩ := exists_log (contDiff_shadow.comp hc)
    (fun t => congrArg shadow (hp t)) h0
  obtain rfl : k = k' := by
    have h1 := hk.symm.trans hk'
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    exact_mod_cast mul_left_cancel₀ h2 h1
  set F : ℝ → ℝ → ℂ := fun u t => (1 - u) * f t + u * (Real.log (3 / 2) + 2 * π * I * k * t)
    with hF
  have hFs : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.2 := hf.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := h2.comp contDiff_fst
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) := h2.comp contDiff_snd
    exact ((contDiff_const.sub h3).mul h1).add (h3.mul (contDiff_const.add (contDiff_const.mul h4)))
  have hFp : ∀ u t, Complex.exp (F u (t + 1)) = Complex.exp (F u t) := fun u t => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    simp only [hF, hf1]
    push_cast
    ring
  set C : ℝ → ℝ → ℝ × ℝ × ℝ := fun u t =>
    ((Complex.exp (F u t)).re, (Complex.exp (F u t)).im, (1 - u) * c t 2) with hC
  have hCs : ContDiff ℝ 2 fun p : ℝ × ℝ => C p.1 p.2 := by
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => Complex.exp (F p.1 p.2) :=
      (hFs.of_le (by norm_cast)).cexp
    have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => c p.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
        ((hc.of_le (by norm_cast)).comp contDiff_snd)
    exact (Complex.reCLM.contDiff.comp h1).prodMk ((Complex.imCLM.contDiff.comp h1).prodMk
      ((contDiff_const.sub contDiff_fst).mul h2))
  have h1 := gaussLinking_eq_of_disjoint_on_uIcc (T := 1) (c₁ := C)
    (c₂ := fun _ t => coords3 (meridian r t)) (u := 0) (u' := 1) hCs
    (contDiff_meridian.comp (contDiff_const.prodMk contDiff_snd))
    (fun u t => by simp only [hC, hFp, hp t]) (fun _ t => by rw [periodic_meridian])
    fun u hu s t e => by
      rw [uIcc_of_le zero_le_one] at hu
      have e' : coords3 !₂[(Complex.exp (F u s)).re, (Complex.exp (F u s)).im, (1 - u) * c s 2] =
          coords3 (meridian r t) := e
      refine meridian_ne hr ?_ ?_ t (Knot.coords3_injective e')
      · have h3 := Annulus.mem_thickening_region.1 (hm s)
        rw [show shadow (c s) = Complex.exp (f s) from (hexp s).symm, Complex.norm_exp,
          Real.one_lt_exp_iff, ← Real.lt_log_iff_exp_lt two_pos] at h3
        have h4 : (F u s).re = (1 - u) * (f s).re + u * Real.log (3 / 2) := by
          simp [hF, -Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        have h5 := convex_Ioo 0 (Real.log 2) h3 (show Real.log (3 / 2) ∈ Ioo 0 (Real.log 2) from
          ⟨Real.log_pos (by norm_num), Real.log_lt_log (by norm_num) (by norm_num)⟩)
          (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
        rw [Annulus.mem_thickening_region, show shadow _ = Complex.exp (F u s) from rfl,
          Complex.norm_exp, Real.one_lt_exp_iff, ← Real.lt_log_iff_exp_lt two_pos, h4]
        exact h5
      · have h3 : ((1 - u) * c s 2) ^ 2 ≤ c s 2 ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (sub_nonneg.2 hu.2) (by linarith [hu.1]))
        exact h3.trans_lt (hh s)
  have e0 : C 0 = fun t => coords3 (c t) := by
    funext t
    simp only [hC, hF, coords3_apply]
    have : Complex.exp (f t) = shadow (c t) := hexp t
    simp [this, shadow]
  have e1 : C 1 = fun t => core (k * t) := by
    funext t
    have h2 : Complex.exp (F 1 t) = 3 / 2 * Complex.exp ((2 * π * (k * t) : ℝ) * I) := by
      simp only [hF]
      rw [Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      push_cast
      ring_nf
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num] at h2
    simp only [hC, core, h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_self, zero_mul]
  have hM : ContDiff ℝ 1 fun t => coords3 (meridian r t) :=
    (contDiff_meridian.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
  have hne : ∀ s t, coords3 (meridian r s) ≠ core t := meridian_ne_core (by linarith)
  have hC1 : ContDiff ℝ 1 core := contDiff_core.of_le one_le_two
  have hCk : ContDiff ℝ 1 fun t => core (k * t) := hC1.comp (contDiff_const.mul contDiff_id)
  rw [← e0, h1, e1, gaussLinking_symm zero_le_one hCk hM fun s t => (hne t _).symm,
    gaussLinking_comp_int_mul_right hM hC1 periodic_core hne, gaussLinking_core hr]
  ring

end SkeinCount
