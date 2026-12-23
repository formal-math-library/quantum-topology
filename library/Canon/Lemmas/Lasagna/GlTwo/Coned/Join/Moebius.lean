/-
The dilations of the four-ball that fix two points of its sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Basic

/-!
# Dilations of the ball

For a unit vector `e` and a vector `w` with `⟪w, e⟫ = -1` the inversion about `e` turns the
homotheties of centre `-w` into maps of the closed ball which fix `e` and the image `q` of that
centre.  In the vector `y` from `e` they are rational without a pole on the ball; with the
logarithm of the factor as parameter they are a change of the ball that draws every compact set
without `e` to `q` in the past.

## Main definitions and results

* `Lasagna.GlTwo.dilMap`, `Lasagna.GlTwo.dilMap_dilMap`: the maps and their composition.
* `Lasagna.GlTwo.dilation`: the change.
* `Lasagna.GlTwo.eventually_dilMap_mem`: compact sets go near `q`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {e w : E4}

/-- The direction of the moved vector from `e`. -/
def dilNumer (w : E4) (t : ℝ) (y : E4) : E4 := (2 * t) • y + (‖y‖ ^ 2 * (1 - t)) • w

/-- The denominator: the square of the moved inverted vector, over that of `y`. -/
def dilDenom (w : E4) (t : ℝ) (y : E4) : ℝ :=
  4 * t ^ 2 + 4 * t * (1 - t) * ⟪y, w⟫ + (1 - t) ^ 2 * ‖y‖ ^ 2 * ‖w‖ ^ 2

/-- The dilation by the factor `t` with the axis `w` about `e`. -/
def dilMap (e w : E4) (t : ℝ) (x : E4) : E4 :=
  e + (2 / dilDenom w t (x - e)) • dilNumer w t (x - e)

theorem norm_dilNumer_sq (t : ℝ) (y : E4) :
    ‖dilNumer w t y‖ ^ 2 = ‖y‖ ^ 2 * dilDenom w t y := by
  rw [dilNumer, dilDenom, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem norm_smul_dilNumer_sq {t : ℝ} {y : E4} (h : dilDenom w t y ≠ 0) :
    ‖(2 / dilDenom w t y) • dilNumer w t y‖ ^ 2 = 4 * ‖y‖ ^ 2 / dilDenom w t y := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_dilNumer_sq]
  field_simp
  ring

theorem dilNumer_dilNumer {s t : ℝ} {y : E4} (h : dilDenom w t y ≠ 0) :
    dilNumer w s ((2 / dilDenom w t y) • dilNumer w t y) =
      (4 / dilDenom w t y) • dilNumer w (s * t) y := by
  rw [dilNumer, norm_smul_dilNumer_sq h, dilNumer, dilNumer]
  module

theorem dilDenom_dilNumer {s t : ℝ} {y : E4} (h : dilDenom w t y ≠ 0) :
    dilDenom w s ((2 / dilDenom w t y) • dilNumer w t y) * dilDenom w t y =
      4 * dilDenom w (s * t) y := by
  have hi : ⟪(2 / dilDenom w t y) • dilNumer w t y, w⟫ =
      2 / dilDenom w t y * (2 * t * ⟪y, w⟫ + ‖y‖ ^ 2 * (1 - t) * ‖w‖ ^ 2) := by
    rw [dilNumer, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [dilDenom, hi, norm_smul_dilNumer_sq h]
  field_simp
  simp only [dilDenom]
  ring

/-- **Dilations compose by multiplying their factors.** -/
theorem dilMap_dilMap {s t : ℝ} {x : E4} (h : dilDenom w t (x - e) ≠ 0)
    (h' : dilDenom w (s * t) (x - e) ≠ 0) :
    dilDenom w s (dilMap e w t x - e) ≠ 0 ∧ dilMap e w s (dilMap e w t x) =
      dilMap e w (s * t) x := by
  have hd := dilDenom_dilNumer (s := s) h
  simp only [dilMap, add_sub_cancel_left]
  have hs : dilDenom w s ((2 / dilDenom w t (x - e)) • dilNumer w t (x - e)) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hd
    exact h' (by linarith)
  refine ⟨hs, ?_⟩
  rw [dilNumer_dilNumer h, smul_smul, eq_div_iff h |>.2 hd]
  congr 2
  field_simp

theorem dilDenom_one (y : E4) : dilDenom w 1 y = 4 := by simp [dilDenom]

theorem dilMap_one (x : E4) : dilMap e w 1 x = x := by
  simp [dilMap, dilDenom_one, dilNumer, smul_smul]
  norm_num

theorem dilDenom_zero (y : E4) : dilDenom w 0 y = ‖y‖ ^ 2 * ‖w‖ ^ 2 := by simp [dilDenom]

/-- The denominator has no zero on the ball. -/
theorem dilDenom_pos (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = -1) {t : ℝ} (ht : 0 < t) {x : E4}
    (hx : ‖x‖ ≤ 1) : 0 < dilDenom w t (x - e) := by
  rcases eq_or_ne (x - e) 0 with h0 | h0
  · rw [h0]
    simp [dilDenom]
    positivity
  have hy : 0 < ‖x - e‖ ^ 2 := by positivity
  have hin : ⟪dilNumer w t (x - e), e⟫ < 0 := by
    rw [dilNumer, inner_add_left, real_inner_smul_left, real_inner_smul_left, hw]
    have : ‖x‖ ^ 2 = ‖x - e‖ ^ 2 + 2 * ⟪x - e, e⟫ + 1 := by
      have := norm_add_sq_real (x - e) e
      rwa [sub_add_cancel, he, one_pow] at this
    nlinarith [(sq_le_one_iff₀ (norm_nonneg x)).2 hx]
  have hn : 0 < ‖dilNumer w t (x - e)‖ ^ 2 := by
    have hne : dilNumer w t (x - e) ≠ 0 := fun h => by simp [h] at hin
    positivity
  rw [norm_dilNumer_sq] at hn
  exact pos_of_mul_pos_right hn hy.le

theorem norm_dilMap_sq (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = -1) {t : ℝ} {x : E4}
    (h : dilDenom w t (x - e) ≠ 0) :
    ‖dilMap e w t x‖ ^ 2 - 1 = 4 * t * (‖x‖ ^ 2 - 1) / dilDenom w t (x - e) := by
  have h1 : ‖x‖ ^ 2 = ‖x - e‖ ^ 2 + 2 * ⟪x - e, e⟫ + 1 := by
    have := norm_add_sq_real (x - e) e
    rwa [sub_add_cancel, he, one_pow] at this
  rw [dilMap, norm_add_sq_real, he, norm_smul_dilNumer_sq h, real_inner_smul_right,
    real_inner_comm, dilNumer, inner_add_left, real_inner_smul_left, real_inner_smul_left, hw, h1]
  field_simp
  ring

theorem norm_dilMap_le (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = -1) {t : ℝ} (ht : 0 < t) {x : E4}
    (hx : ‖x‖ ≤ 1) : ‖dilMap e w t x‖ ≤ 1 := by
  have hp := dilDenom_pos he hw ht hx
  have h := norm_dilMap_sq he hw hp.ne'
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  have : 4 * t * (‖x‖ ^ 2 - 1) / dilDenom w t (x - e) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.2 ((sq_le_one_iff₀ (norm_nonneg x)).2 hx))) hp.le
  exact sub_nonpos.1 (h.trans_le this)

/-- The axis from `e` to a second point of the sphere. -/
def dilAxis (e q : E4) : E4 := (2 / ‖q - e‖ ^ 2) • (q - e)

theorem inner_dilAxis (he : ‖e‖ = 1) {q : E4} (hq : ‖q‖ = 1) (hne : q ≠ e) :
    ⟪dilAxis e q, e⟫ = -1 := by
  have h1 := norm_add_sq_real (q - e) e
  rw [sub_add_cancel, he, hq] at h1
  have h0 : ‖q - e‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  rw [dilAxis, real_inner_smul_left]
  field_simp
  linarith

theorem dilAxis_ne_zero {q : E4} (hne : q ≠ e) : dilAxis e q ≠ 0 :=
  smul_ne_zero (div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))))
    (sub_ne_zero.2 hne)

/-- The second point is fixed. -/
theorem dilMap_axis {q : E4} (hne : q ≠ e) (t : ℝ) : dilMap e (dilAxis e q) t q = q := by
  have h0 : ‖q - e‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  have hd : dilDenom (dilAxis e q) t (q - e) = 4 := by
    rw [dilDenom, dilAxis, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hn : dilNumer (dilAxis e q) t (q - e) = (2 : ℝ) • (q - e) := by
    rw [dilNumer, dilAxis, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  rw [dilMap, hd, hn, smul_smul]
  norm_num

/-- At the factor `0` everything but `e` is at the second point. -/
theorem dilMap_zero {q x : E4} (hne : q ≠ e) (hx : x ≠ e) : dilMap e (dilAxis e q) 0 x = q := by
  have h0 : ‖q - e‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
  have h1 : ‖x - e‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [dilMap, dilDenom_zero, dilNumer, dilAxis, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    smul_smul]
  simp only [mul_zero, zero_smul, zero_add, sub_zero, mul_one, smul_smul]
  rw [show 2 / (‖x - e‖ ^ 2 * ((2 / ‖q - e‖ ^ 2) ^ 2 * ‖q - e‖ ^ 2)) *
    (‖x - e‖ ^ 2 * (2 / ‖q - e‖ ^ 2)) = 1 by field_simp, one_smul, add_sub_cancel]

theorem contDiff_dilDenom (e w : E4) :
    ContDiff ℝ ∞ fun x : ℝ × E4 => dilDenom w x.1 (x.2 - e) := by
  unfold dilDenom
  exact ((contDiff_const.mul (contDiff_fst.pow 2)).add (((contDiff_const.mul contDiff_fst).mul
    (contDiff_const.sub contDiff_fst)).mul
      ((contDiff_snd.sub contDiff_const).inner ℝ contDiff_const))).add
    ((((contDiff_const.sub contDiff_fst).pow 2).mul
      ((contDiff_snd.sub contDiff_const).norm_sq ℝ)).mul contDiff_const)

theorem contDiffAt_dilMap {x : ℝ × E4} (h : dilDenom w x.1 (x.2 - e) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E4 => dilMap e w x.1 x.2) x := by
  have hn : ContDiff ℝ ∞ fun x : ℝ × E4 => dilNumer w x.1 (x.2 - e) :=
    ((contDiff_const.mul contDiff_fst).smul (contDiff_snd.sub contDiff_const)).add
      ((((contDiff_snd.sub contDiff_const).norm_sq ℝ).mul
        (contDiff_const.sub contDiff_fst)).smul contDiff_const)
  exact contDiffAt_const.add
    ((contDiffAt_const.div (contDiff_dilDenom e w).contDiffAt h).smul hn.contDiffAt)

/-- **Compact sets without `e` are drawn to the second point.** -/
theorem eventually_dilMap_mem {q : E4} (hne : q ≠ e) {K : Set E4} (hK : IsCompact K)
    (he : e ∉ K) {U : Set E4} (hU : U ∈ 𝓝 q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, dilMap e (dilAxis e q) t x ∈ U := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hxe : x ≠ e := fun h => he (h ▸ hx)
  have h0 : dilDenom (dilAxis e q) 0 (x - e) ≠ 0 := by
    rw [dilDenom_zero]
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxe)))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (dilAxis_ne_zero hne)))
  have hc := (contDiffAt_dilMap (x := ((0 : ℝ), x)) h0).continuousAt
  rw [ContinuousAt, dilMap_zero hne hxe] at hc
  exact (nhds_prod_eq (X := ℝ) (Y := E4)) ▸ hc hU

theorem contDiffAt_dilMap_exp {x : ℝ × E4} (h : dilDenom w (Real.exp x.1) (x.2 - e) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E4 => dilMap e w (Real.exp x.1) x.2) x :=
  ContDiffAt.comp (g := fun x : ℝ × E4 => dilMap e w x.1 x.2)
    (f := fun x : ℝ × E4 => (Real.exp x.1, x.2)) x (contDiffAt_dilMap h)
    ((Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd).contDiffAt

theorem contDiff_dilDenom_exp (e w : E4) :
    ContDiff ℝ ∞ fun x : ℝ × E4 => dilDenom w (Real.exp x.1) (x.2 - e) :=
  (contDiff_dilDenom e w).comp ((Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd)

theorem dilMap_exp_neg {s : ℝ} {x : E4} (h : dilDenom w (Real.exp s) (x - e) ≠ 0) :
    dilDenom w (Real.exp (-s)) (dilMap e w (Real.exp s) x - e) ≠ 0 ∧
      dilMap e w (Real.exp (-s)) (dilMap e w (Real.exp s) x) = x := by
  have hm : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have h' := dilMap_dilMap (s := Real.exp (-s)) h (by rw [hm, dilDenom_one]; norm_num)
  rwa [hm, dilMap_one] at h'

theorem det_fderiv_dilMap_pos (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = -1) (s : ℝ) :
    0 < (fderiv ℝ (fun x => dilMap e w (Real.exp s) x) 0).det :=
  have hne : ∀ u : ℝ, dilDenom w (Real.exp u) ((0 : E4) - e) ≠ 0 := fun u =>
    (dilDenom_pos he hw (Real.exp_pos u) (x := 0) (by simp)).ne'
  det_fderiv_pos_of_family (f := fun x : ℝ × E4 => dilMap e w (Real.exp x.1) x.2)
    (g := fun x : ℝ × E4 => dilMap e w (Real.exp (-x.1)) x.2)
    (fun u => contDiffAt_dilMap_exp (x := (u, (0 : E4))) (hne u))
    (fun u => ContDiffAt.comp (g := fun x : ℝ × E4 => dilMap e w (Real.exp x.1) x.2)
      (f := fun x : ℝ × E4 => (-x.1, x.2)) _
      (contDiffAt_dilMap_exp (x := (-u, dilMap e w (Real.exp u) 0)) (dilMap_exp_neg (hne u)).1)
      (contDiff_fst.neg.prodMk contDiff_snd).contDiffAt)
    (fun u => eventually_of_mem ((isOpen_ne.preimage ((contDiff_dilDenom_exp e w).continuous.comp
      (continuous_const.prodMk continuous_id))).mem_nhds (hne u)) fun _ hx =>
        (dilMap_exp_neg hx).2)
    (fun y => by simp [dilMap_one]) s

/-- **The dilations as a change of the ball**, by the logarithm of the factor. -/
def dilation (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = -1) : BallChange ℝ :=
  BallChange.ofMaps (fun x => dilMap e w (Real.exp x.1) x.2)
    (fun x => dilMap e w (Real.exp (-x.1)) x.2)
    (U := {x | dilDenom w (Real.exp x.1) (x.2 - e) ≠ 0})
    (V := {x | dilDenom w (Real.exp (-x.1)) (x.2 - e) ≠ 0})
    (isOpen_ne_fun (contDiff_dilDenom_exp e w).continuous continuous_const)
    (isOpen_ne_fun ((contDiff_dilDenom_exp e w).continuous.comp
      (continuous_fst.neg.prodMk continuous_snd)) continuous_const)
    (fun _ hx => (contDiffAt_dilMap_exp hx).contDiffWithinAt)
    (fun x hx => (ContDiffAt.comp (g := fun x : ℝ × E4 => dilMap e w (Real.exp x.1) x.2)
      (f := fun x : ℝ × E4 => (-x.1, x.2)) x (contDiffAt_dilMap_exp (x := (-x.1, x.2)) hx)
      (contDiff_fst.neg.prodMk contDiff_snd).contDiffAt).contDiffWithinAt)
    (fun _ hx => dilMap_exp_neg hx)
    (fun x hx => by simpa using dilMap_exp_neg (s := -x.1) hx)
    (fun s _ hy => ⟨(dilDenom_pos he hw (Real.exp_pos s) hy).ne',
      norm_dilMap_le he hw (Real.exp_pos s) hy⟩)
    (fun s _ hy => ⟨(dilDenom_pos he hw (Real.exp_pos (-s)) hy).ne',
      norm_dilMap_le he hw (Real.exp_pos (-s)) hy⟩)
    (det_fderiv_dilMap_pos he hw)

theorem dilation_coord (he : ‖e‖ = 1) (hw : ⟪w, e⟫ = -1) (s : ℝ) (x : E4) :
    (dilation he hw).coord (s, x) = dilMap e w (Real.exp s) x := rfl

end Lasagna.GlTwo

end
