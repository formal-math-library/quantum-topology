/-
Sheets cut out by cubics whose coefficients depend on a base plane.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cubic sheets

Over the plane of `w`, with `u = ‖w‖²`, the sheet `x³ - p(u) x + a(u) + b(u) Re w = 0` takes on
the ray `Re w > 0` the constant term `q₊(u) = a + b √u` and on the opposite ray `q₋(u)`.  If `b`
has one sign, the sheet is regular as soon as on both rays the constant term is never tangent to
the discriminant, that is `q' ≠ p' x` at each double root `x`.

## Main definitions and results

* `Lasagna.TwistModel.NoTangency p q u`: no tangency at the parameter `u`.
* `Lasagna.TwistModel.cubicSheet p qp qm`: the sheet with given terms on the two rays.
* `Lasagna.TwistModel.fderiv_cubicSheet_ne_zero`: regularity.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- At the parameter `u` the constant term `q` is not tangent to the discriminant of
`x³ - p x + q`. -/
def NoTangency (p q : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ x : ℝ, x ^ 3 - p u * x + q u = 0 → 3 * x ^ 2 = p u → deriv q u ≠ deriv p u * x

/-- A positive smooth function that agrees with the identity from `1/2` on. -/
def clamp (u : ℝ) : ℝ := 1 + Real.smoothTransition (4 * u - 1) * (u - 1)

theorem contDiff_clamp : ContDiff ℝ ∞ clamp :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).mul (contDiff_id.sub contDiff_const))

theorem clamp_of_le {u : ℝ} (hu : 1 / 2 ≤ u) : clamp u = u := by
  rw [clamp, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem clamp_pos (u : ℝ) : 0 < clamp u := by
  rcases le_or_gt u (1 / 4) with h | h
  · simp [clamp, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * u - 1 ≤ 0)]
  · have h0 := Real.smoothTransition.nonneg (4 * u - 1)
    have h1 := Real.smoothTransition.le_one (4 * u - 1)
    unfold clamp
    rcases le_or_gt 1 u with hu | hu
    · nlinarith
    · nlinarith

/-- The square root, smoothly continued below `1/2`. -/
def root (u : ℝ) : ℝ := Real.sqrt (clamp u)

theorem root_pos (u : ℝ) : 0 < root u := Real.sqrt_pos.2 (clamp_pos u)

theorem contDiff_root : ContDiff ℝ ∞ root := contDiff_clamp.sqrt fun u => (clamp_pos u).ne'

theorem root_of_le {u : ℝ} (hu : 1 / 2 ≤ u) : root u = Real.sqrt u := by
  rw [root, clamp_of_le hu]

/-- The cubic with constant term `qp` on the ray `Re w > 0` and `qm` on the opposite one, affine
in `Re w` on each circle. -/
def cubicSheet (p qp qm : ℝ → ℝ) (q : Slice) : ℝ :=
  q.2 ^ 3 - p (‖q.1‖ ^ 2) * q.2 + (qp (‖q.1‖ ^ 2) + qm (‖q.1‖ ^ 2)) / 2 +
    (qp (‖q.1‖ ^ 2) - qm (‖q.1‖ ^ 2)) / (2 * root (‖q.1‖ ^ 2)) * q.1.re

/-- A family of cubic sheets is smooth. -/
theorem contDiff_cubicSheet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p qp qm : E → ℝ → ℝ} (hp : ContDiff ℝ ∞ (uncurry p)) (hqp : ContDiff ℝ ∞ (uncurry qp))
    (hqm : ContDiff ℝ ∞ (uncurry qm)) :
    ContDiff ℝ ∞ fun y : E × Slice => cubicSheet (p y.1) (qp y.1) (qm y.1) y.2 := by
  have hu : ContDiff ℝ ∞ fun y : E × Slice => ‖y.2.1‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)
  have hx : ContDiff ℝ ∞ fun y : E × Slice => y.2.2 := contDiff_snd.comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun y : E × Slice => y.2.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ fun y : E × Slice => qp y.1 (‖y.2.1‖ ^ 2) :=
    hqp.comp (contDiff_fst.prodMk hu)
  have hB : ContDiff ℝ ∞ fun y : E × Slice => qm y.1 (‖y.2.1‖ ^ 2) :=
    hqm.comp (contDiff_fst.prodMk hu)
  refine (((hx.pow 3).sub ((hp.comp (contDiff_fst.prodMk hu)).mul hx)).add
    ((hA.add hB).div_const 2)).add (((hA.sub hB).div
      (contDiff_const.mul (contDiff_root.comp hu)) fun y => ?_).mul hre)
  simpa using (root_pos _).ne'

/-- On the circle of parameter `u` the sheet is affine in `Re w`. -/
theorem cubicSheet_eq {p qp qm : ℝ → ℝ} {q : Slice} (hu : 1 / 2 ≤ ‖q.1‖ ^ 2) :
    cubicSheet p qp qm q = q.2 ^ 3 - p (‖q.1‖ ^ 2) * q.2 +
      (qp (‖q.1‖ ^ 2) * (‖q.1‖ + q.1.re) + qm (‖q.1‖ ^ 2) * (‖q.1‖ - q.1.re)) / (2 * ‖q.1‖) := by
  have h : ‖q.1‖ ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  rw [cubicSheet, root_of_le hu, Real.sqrt_sq (norm_nonneg _)]
  field_simp
  ring

/-- **Regularity of cubic sheets.** -/
theorem fderiv_cubicSheet_ne_zero {p qp qm : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hqp : ContDiff ℝ ∞ qp) (hqm : ContDiff ℝ ∞ qm) {q : Slice} (hu : 1 / 2 < ‖q.1‖ ^ 2)
    (hle : ∀ v, qm v ≤ qp v) (h0 : cubicSheet p qp qm q = 0)
    (hp' : NoTangency p qp (‖q.1‖ ^ 2)) (hm' : NoTangency p qm (‖q.1‖ ^ 2)) :
    fderiv ℝ (cubicSheet p qp qm) q ≠ 0 := by
  set u := ‖q.1‖ ^ 2 with hu'
  set r := root u with hr
  have hr0 : 0 < r := root_pos u
  have hre : r ^ 2 = u := by rw [hr, root, clamp_of_le hu.le, Real.sq_sqrt (sq_nonneg _)]
  set δ := fun v => (qp v - qm v) / (2 * root v) with hδ
  set α := fun v => (qp v + qm v) / 2 with hα
  have hrd : HasDerivAt root (1 / (2 * r)) u := by
    have he : root =ᶠ[𝓝 u] Real.sqrt := by
      filter_upwards [Ioi_mem_nhds hu] with v hv using root_of_le (le_of_lt hv)
    rw [hr, root_of_le hu.le]
    exact (Real.hasDerivAt_sqrt ((lt_of_le_of_lt (by norm_num) hu).ne')).congr_of_eventuallyEq he
  have hd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasDerivAt f (deriv f u) u := fun f hf =>
    (hf.differentiable (by simp) u).hasDerivAt
  have hαd : HasDerivAt α ((deriv qp u + deriv qm u) / 2) u :=
    ((hd _ hqp).add (hd _ hqm)).div_const 2
  have hδd : HasDerivAt δ (((deriv qp u - deriv qm u) * (2 * r) -
      (qp u - qm u) * (2 * (1 / (2 * r)))) / (2 * r) ^ 2) u :=
    ((hd _ hqp).sub (hd _ hqm)).div (hrd.const_mul 2) (by simpa [hr] using hr0.ne')
  set δ' := ((deriv qp u - deriv qm u) * (2 * r) -
      (qp u - qm u) * (2 * (1 / (2 * r)))) / (2 * r) ^ 2 with hδ'
  -- where the two terms agree their derivatives agree
  have hflat : qp u = qm u → deriv qp u = deriv qm u := fun he => by
    have hmin : IsLocalMin (qp - qm) u := Eventually.of_forall fun v => by
      simp only [Pi.sub_apply]
      linarith [hle v]
    have h1 := hmin.deriv_eq_zero
    rw [deriv_sub (hd _ hqp).differentiableAt (hd _ hqm).differentiableAt] at h1
    exact sub_eq_zero.1 h1
  intro hzero
  have hn : HasFDerivAt (fun y : Slice => ‖y.1‖ ^ 2)
      ((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hx : HasFDerivAt (fun y : Slice => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q := hasFDerivAt_snd
  have hw : HasFDerivAt (fun y : Slice => y.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_fst
  have hG := (((hx.pow 3).sub (((hd _ hp).comp_hasFDerivAt q hn).mul hx)).add
    (hαd.comp_hasFDerivAt q hn)).add ((hδd.comp_hasFDerivAt q hn).mul hw)
  have hval : ∀ v : Slice, (3 * q.2 ^ 2 - p u) * v.2 +
      2 * (q.1.re * v.1.re + q.1.im * v.1.im) *
        (-(deriv p u) * q.2 + (deriv qp u + deriv qm u) / 2 + δ' * q.1.re) +
      δ u * v.1.re = 0 := fun v => by
    have h := DFunLike.congr_fun (hG.fderiv.symm.trans hzero) v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
      innerSL_apply_apply, comp_apply, zero_apply, smul_eq_mul, nsmul_eq_mul,
      Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, ← hu'] at h
    push_cast at h
    linear_combination h
  set C := -(deriv p u) * q.2 + (deriv qp u + deriv qm u) / 2 + δ' * q.1.re with hC
  have hx0 : 3 * q.2 ^ 2 = p u := by
    have := hval (0, 1)
    simp at this
    exact sub_eq_zero.1 this
  have hy : 2 * q.1.im * C = 0 := by simpa using hval (Complex.I, 0)
  have h1 : 2 * q.1.re * C + δ u = 0 := by simpa using hval (1, 0)
  have hnorm : q.1.re ^ 2 + q.1.im ^ 2 = r ^ 2 := by
    rw [hre, hu', Complex.sq_norm, Complex.normSq_apply]
    ring
  have hG0 : q.2 ^ 3 - p u * q.2 + (qp u + qm u) / 2 + δ u * q.1.re = 0 := h0
  rcases eq_or_ne (qp u) (qm u) with heq | hne
  · -- the same term on the whole circle
    have hδ0 : δ u = 0 := by simp [hδ, heq]
    have hδ'0 : δ' = 0 := by simp [hδ', heq, hflat heq]
    rw [hδ0, add_zero] at h1
    have hC0 : C = 0 := by
      by_contra hC0
      have hi : q.1.im = 0 := by simpa [hC0] using hy
      have hr' : q.1.re = 0 := by simpa [hC0] using h1
      rw [hi, hr'] at hnorm
      nlinarith [hr0]
    refine hp' q.2 ?_ hx0 ?_
    · rw [hδ0] at hG0
      linarith [heq]
    · rw [hC, hδ'0, ← hflat heq] at hC0
      linarith
  · have hδne : δ u ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (by simpa [hr] using hr0.ne')
    have hi : q.1.im = 0 := by
      by_contra hi
      have hC0 : C = 0 := by simpa [hi] using hy
      rw [hC0] at h1
      exact hδne (by linarith)
    rw [hi] at hnorm
    have hsq : (q.1.re - r) * (q.1.re + r) = 0 := by linear_combination hnorm
    rcases mul_eq_zero.1 hsq with h | h
    · have hre' : q.1.re = r := sub_eq_zero.1 h
      refine hp' q.2 ?_ hx0 ?_
      · rw [hre', hδ] at hG0
        simp only [← hr] at hG0
        field_simp at hG0
        linarith
      · rw [hC, hre', hδ, hδ'] at h1
        simp only [← hr] at h1
        field_simp at h1
        nlinarith [hr0]
    · have hre' : q.1.re = -r := add_eq_zero_iff_eq_neg.1 h
      refine hm' q.2 ?_ hx0 ?_
      · rw [hre', hδ] at hG0
        simp only [← hr] at hG0
        field_simp at hG0
        linarith
      · rw [hC, hre', hδ, hδ'] at h1
        simp only [← hr] at h1
        field_simp at h1
        nlinarith [hr0]

end Lasagna.TwistModel

end
