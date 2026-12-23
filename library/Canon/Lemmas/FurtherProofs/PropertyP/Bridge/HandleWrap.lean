/-
A map which turns a plane around a line near a closed curve.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CapFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnRows

/-!
# Turning a plane around a line

Let `(p, x)` be the points of the space `ℂ × ℝ`.  In the plane where `p` is imaginary `capHeight`
has a closed curve of zeros.  Around this curve the real part of `p` and the value of `capHeight`
are the coordinates `capPoint`.  There is a map which is the identity at the bottom of the curve,
and which at the other points turns the plane around the line `p = 0`, by the angle of `capPoint`.
Its derivative is joined to one by a path of invertible matrices, which are one at the bottom.

## Main results

* `FurtherProofs.PropertyP.exists_wrap`
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinate around the closed curve. -/
def capPoint (q : ℂ × ℝ) : ℂ := ⟨q.1.re, capHeight (q.1.im, q.2)⟩

private theorem contDiffOn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => (⟨f x, g x⟩ : ℂ)) s :=
  Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem contDiff_re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff

private theorem contDiff_im : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff

theorem contDiff_capPoint : ContDiff ℝ ∞ capPoint := by
  rw [← contDiffOn_univ]
  have h1 := contDiff_re
  have h2 := contDiff_im
  exact contDiffOn_mk (by fun_prop) ((contDiff_capHeight.comp (by fun_prop)).contDiffOn)

/-- The map which turns the plane of the points without real part around a line. -/
def wrap (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (((Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 / ‖capPoint q‖ : ℝ) * capPoint q,
    (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).2)

/-- The inverse of `wrap`. -/
def unwrap (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  let ρ := capHeight (‖q.1‖, q.2)
  let b := Θ (ρ / ‖q.1‖ * q.1.im - ρ) (‖q.1‖, q.2)
  (⟨ρ / ‖q.1‖ * q.1.re, b.1⟩, b.2)

variable {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {q : ℂ × ℝ}

private theorem abs_capHeight_lt (hq : ‖capPoint q‖ < 1 / 16) :
    |capHeight (q.1.im, q.2)| < 1 / 16 := (Complex.abs_im_le_norm (capPoint q)).trans_lt hq

private theorem capHeight_le_one (hq : ‖capPoint q‖ < 1 / 16) : capHeight (q.1.im, q.2) ≤ 1 :=
  ((le_abs_self _).trans (abs_capHeight_lt hq).le).trans (by norm_num)

theorem IsCapFlow.capHeight_wrap (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16) :
    capHeight (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)) = ‖capPoint q‖ := by
  rw [h.capHeight_apply (abs_capHeight_lt hq)]
  · exact add_sub_cancel _ _
  · exact (congrArg abs (add_sub_cancel _ _)).trans_lt (by rwa [abs_norm])

theorem IsCapFlow.fst_pos (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16) (h0 : capPoint q ≠ 0) :
    0 < (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 :=
  (norm_pos_iff.2 h0).trans_le ((h.capHeight_wrap hq).symm.trans_le (capHeight_le _))

theorem IsCapFlow.norm_wrap (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16) (h0 : capPoint q ≠ 0) :
    ‖(wrap Θ q).1‖ = (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 := by
  have h1 := norm_pos_iff.2 h0
  rw [wrap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
    have := h.fst_pos hq h0; positivity), div_mul_cancel₀ _ h1.ne']

theorem IsCapFlow.unwrap_wrap (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16)
    (h0 : capPoint q ≠ 0) : unwrap Θ (wrap Θ q) = q := by
  have h1 := norm_pos_iff.2 h0
  have h2 := h.fst_pos hq h0
  have h3 := h.capHeight_wrap hq
  simp only [unwrap]
  rw [h.norm_wrap hq h0]
  simp only [wrap, Prod.mk.eta, h3, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h4 : ∀ x, ‖capPoint q‖ / (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 *
      ((Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 / ‖capPoint q‖ * x) = x := fun x => by
    field_simp
  rw [h4, h4, ← h.add, sub_add_sub_cancel, sub_self, h.zero]
  rfl

theorem IsCapFlow.wrap_unwrap (h : IsCapFlow Θ) (hq : capHeight (‖q.1‖, q.2) ∈ Ioo 0 (1 / 16)) :
    capPoint (unwrap Θ q) ≠ 0 ∧ ‖capPoint (unwrap Θ q)‖ < 1 / 16 ∧ wrap Θ (unwrap Θ q) = q := by
  obtain ⟨h1, h2⟩ := hq
  have h3 : 0 < ‖q.1‖ := h1.trans_le (capHeight_le _)
  have h4 : capPoint (unwrap Θ q) = (capHeight (‖q.1‖, q.2) / ‖q.1‖ : ℝ) * q.1 := by
    refine Complex.ext (Complex.re_ofReal_mul _ _).symm ((h.capHeight_apply ?_ ?_).trans ?_)
    · rwa [abs_of_pos h1]
    · rw [add_sub_cancel, abs_mul, abs_of_pos (div_pos h1 h3)]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm q.1) (by positivity)).trans_lt ?_
      rwa [div_mul_cancel₀ _ h3.ne']
    · rw [add_sub_cancel, Complex.im_ofReal_mul]
  have h5 : ‖capPoint (unwrap Θ q)‖ = capHeight (‖q.1‖, q.2) := by
    rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ h3.ne']
  refine ⟨norm_pos_iff.1 (h5 ▸ h1), h5 ▸ h2, ?_⟩
  have h6 : Θ (capHeight (‖q.1‖, q.2) - (capPoint (unwrap Θ q)).im)
      ((unwrap Θ q).1.im, (unwrap Θ q).2) = (‖q.1‖, q.2) := by
    rw [h4, Complex.im_ofReal_mul]
    simp only [unwrap]
    rw [Prod.mk.eta, ← h.add, sub_add_sub_cancel, sub_self, h.zero]
  rw [wrap, h5, h6, h4, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ h1.ne',
    div_self h3.ne', Complex.ofReal_one, one_mul]

theorem IsCapFlow.wrap_eq (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16) (h0 : capPoint q ≠ 0)
    (h1 : q.1.im < 1) (h2 : |q.2| < 2) : wrap Θ q = q := by
  have h3 : capHeight (q.1.im, q.2) = q.1.im := capHeight_eq h1.le h2.le
  have h4 : capPoint q = q.1 := Complex.ext rfl h3
  have h5 := abs_capHeight_lt hq
  rw [h3] at h5
  rw [h4] at hq h0
  rw [wrap, h4, h.eq h5 h2 (by rwa [add_sub_cancel, abs_norm]), add_sub_cancel,
    div_self (norm_ne_zero_iff.2 h0), Complex.ofReal_one, one_mul]

theorem contDiffOn_norm_capPoint : ContDiffOn ℝ ∞ (fun q => ‖capPoint q‖) {q | capPoint q ≠ 0} :=
  contDiff_capPoint.contDiffOn.norm ℝ fun _ hq => hq

theorem IsCapFlow.contDiffOn_wrap (h : IsCapFlow Θ) :
    ContDiffOn ℝ ∞ (wrap Θ) {q | capPoint q ≠ 0} := by
  have h1 := contDiffOn_norm_capPoint
  have h2 : ContDiffOn ℝ ∞ (fun q => Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2))
      {q | capPoint q ≠ 0} :=
    h.contDiff.comp_contDiffOn (f := fun q : ℂ × ℝ => (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2))
      ((h1.sub (contDiff_im.comp contDiff_capPoint).contDiffOn).prodMk
        ((contDiff_im.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (h2.fst.div h1 fun q hq =>
    norm_ne_zero_iff.2 hq)).mul contDiff_capPoint.contDiffOn).prodMk h2.snd

theorem IsCapFlow.contDiffOn_unwrap (h : IsCapFlow Θ) :
    ContDiffOn ℝ ∞ (unwrap Θ) {q | q.1 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) {q | q.1 ≠ 0} :=
    contDiff_fst.contDiffOn.norm ℝ fun _ hq => hq
  have h2 : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => capHeight (‖q.1‖, q.2)) {q | q.1 ≠ 0} :=
    contDiff_capHeight.comp_contDiffOn (h1.prodMk contDiff_snd.contDiffOn)
  have h3 := h2.div h1 fun q hq => norm_ne_zero_iff.2 hq
  have h4 := h.contDiff.comp_contDiffOn (((h3.mul (contDiff_im.comp contDiff_fst).contDiffOn).sub
    h2).prodMk (h1.prodMk contDiff_snd.contDiffOn))
  exact (contDiffOn_mk (h3.mul (contDiff_re.comp contDiff_fst).contDiffOn) h4.fst).prodMk h4.snd

/-- A path of matrices from one to the rows of the derivative of `wrap`. -/
def wrapRows (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℂ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := Real.smoothTransition p.1
  let w := capPoint p.2
  let g := fderiv ℝ capHeight (p.2.1.im, p.2.2)
  let k := √(g (1, 0) ^ 2 + g (0, 1) ^ 2)
  let L := fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (s * (‖w‖ - w.im), p.2.1.im, p.2.2)
  turnRows (w.re / ‖w‖) (w.im / ‖w‖) (1 - s + s * k) (s * (1 - s) * (1 - g (1, 0) / k))
      (-(s * (g (0, 1) / k))) (1 - s + s * (g (1, 0) / k)) *
    !![1 - s + s * ((Θ (‖w‖ - w.im) (p.2.1.im, p.2.2)).1 / ‖w‖), 0, 0;
      0, (L (0, 1, 0)).1, (L (0, 1, 0)).2; 0, (L (0, 0, 1)).1, (L (0, 0, 1)).2] *
    !![w.im / ‖w‖, -(w.re / ‖w‖), 0; w.re / ‖w‖, w.im / ‖w‖, 0; 0, 0, 1]

private theorem re_sq_add_im_sq (h0 : capPoint q ≠ 0) : ((capPoint q).re / ‖capPoint q‖) ^ 2 +
    ((capPoint q).im / ‖capPoint q‖) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  exact div_self (by
    have := Complex.normSq_pos.2 h0
    rw [Complex.normSq_apply, ← sq, ← sq] at this
    exact this.ne')

theorem IsCapFlow.wrapRows_zero (h : IsCapFlow Θ) (h0 : capPoint q ≠ 0) :
    wrapRows Θ (0, q) = 1 := by
  have h1 : (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.one_fin_three.symm
  have h2 := h.fderiv_eq (r := 0) (a := (q.1.im, q.2)) (.of_forall fun b => by simp [h.zero])
  simp only [wrapRows, Real.smoothTransition.zero, zero_mul, sub_zero, add_zero, neg_zero, h2, h1,
    mul_one]
  exact turnRows_mul (re_sq_add_im_sq h0)

theorem IsCapFlow.wrapRows_eq (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16) (h0 : capPoint q ≠ 0)
    (h1 : q.1.im < 1) (h2 : |q.2| < 2) (t : ℝ) : wrapRows Θ (t, q) = 1 := by
  have h3 : capPoint q = q.1 := Complex.ext rfl (capHeight_eq h1.le h2.le)
  have h4 : (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    Matrix.one_fin_three.symm
  have h5 := fderiv_capHeight_eq (a := (q.1.im, q.2)) h1 h2
  have h6 := re_sq_add_im_sq h0
  rw [h3] at hq h0 h6
  have h7 := Real.smoothTransition.nonneg t
  have h8 := Real.smoothTransition.le_one t
  have h9 := (Complex.abs_im_le_norm q.1).trans_lt hq
  have h10 : |q.1.im + Real.smoothTransition t * (‖q.1‖ - q.1.im)| < 1 / 16 := by
    have h11 : 0 ≤ ‖q.1‖ - q.1.im := sub_nonneg.2 (Complex.im_le_norm q.1)
    rw [abs_lt] at h9 ⊢
    constructor <;> nlinarith [mul_nonneg h7 h11, mul_nonneg (sub_nonneg.2 h8) h11]
  have h11 := h.fderiv_eq (r := Real.smoothTransition t * (‖q.1‖ - q.1.im)) (a := (q.1.im, q.2)) (by
    have h12 : IsOpen {b : ℝ × ℝ | |b.1| < 1 / 16 ∧ |b.2| < 2 ∧
        |b.1 + Real.smoothTransition t * (‖q.1‖ - q.1.im)| < 1 / 16} :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        ((isOpen_lt continuous_snd.abs continuous_const).inter
          (isOpen_lt (continuous_fst.add continuous_const).abs continuous_const))
    filter_upwards [h12.mem_nhds ⟨h9, h2, h10⟩] with b hb
    exact h.eq hb.1 hb.2.1 hb.2.2)
  have h12 : Θ (‖q.1‖ - q.1.im) (q.1.im, q.2) = (‖q.1‖, q.2) := by
    rw [h.eq h9 h2 (by rwa [add_sub_cancel, abs_norm]), add_sub_cancel]
  have h13 : √((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
  simp only [wrapRows, h3, h5, h11, h12, ContinuousLinearMap.coe_fst', h13, h4, div_one, sub_self,
    div_self (norm_ne_zero_iff.2 h0), mul_one, mul_zero, neg_zero, sub_add_cancel]
  exact turnRows_mul h6

private theorem div_sqrt_sq_add {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    (x / √(x ^ 2 + y ^ 2)) ^ 2 + (y / √(x ^ 2 + y ^ 2)) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt h.le, div_self h.ne']

/-- The axis of the path is never zero. -/
private theorem axis_pos {s x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    0 < (s * (1 - s) * (1 - x)) ^ 2 + (-(s * y)) ^ 2 + (1 - s + s * x) ^ 2 := by
  by_contra! h1
  have h2 : s * (1 - s) * (1 - x) = 0 := by nlinarith
  have h3 : s * y = 0 := by nlinarith
  have h4 : 1 - s + s * x = 0 := by nlinarith
  have h5 : s = 1 / 2 := by
    linear_combination (-(s ^ 2) * h + s * y * h3 + (s * x + s - 1) * h4) / 2
  subst h5
  have h6 : x = -1 := by linarith
  subst h6
  norm_num at h2

private theorem one_sub_add_mul_pos (t : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < 1 - Real.smoothTransition t + Real.smoothTransition t * x := by
  have h2 := Real.smoothTransition.nonneg t
  rcases (Real.smoothTransition.le_one t).eq_or_lt with h3 | h3
  · rw [h3]
    linarith
  · nlinarith [mul_nonneg h2 hx.le]

theorem IsCapFlow.det_wrapRows_ne_zero (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16)
    (h0 : capPoint q ≠ 0) (t : ℝ) : (wrapRows Θ (t, q)).det ≠ 0 := by
  have h1 := re_sq_add_im_sq h0
  have h4 := sq_add_sq_capHeight_pos (capHeight_le_one hq)
  have h5 := h.det_ne_zero (Real.smoothTransition t * (‖capPoint q‖ - (capPoint q).im))
    (q.1.im, q.2)
  have h6 := div_pos (h.fst_pos hq h0) (norm_pos_iff.2 h0)
  rw [wrapRows, Matrix.det_mul, Matrix.det_mul,
    det_turnRows (one_sub_add_mul_pos t (Real.sqrt_pos.2 h4)).ne']
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · have h8 := axis_pos (s := Real.smoothTransition t) (div_sqrt_sq_add h4)
    refine (mul_pos (pow_pos h8 3) ?_).ne'
    rcases eq_or_ne ((capPoint q).re / ‖capPoint q‖) 0 with h9 | h9
    · rw [h9] at h1 ⊢
      linarith
    · positivity
  · rw [Matrix.det_fin_two_of] at h5
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (one_sub_add_mul_pos t h6).ne' h5)
    rw [Matrix.det_fin_three]
    simp
    ring
  · refine ne_of_eq_of_ne ?_ one_ne_zero
    rw [Matrix.det_fin_three]
    simp
    linear_combination h1

theorem IsCapFlow.contDiffOn_wrapRows (h : IsCapFlow Θ) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => wrapRows Θ p i j)
      (univ ×ˢ {q | capPoint q ≠ 0 ∧ ‖capPoint q‖ < 1 / 16}) := by
  set S : Set (ℝ × ℂ × ℝ) := univ ×ˢ {q | capPoint q ≠ 0 ∧ ‖capPoint q‖ < 1 / 16}
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => Real.smoothTransition p.1) S :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => capPoint p.2) S :=
    (contDiff_capPoint.comp contDiff_snd).contDiffOn
  have hρ := hw.norm ℝ fun p hp => hp.2.1
  have hρ0 : ∀ p ∈ S, ‖capPoint p.2‖ ≠ 0 := fun p hp => norm_ne_zero_iff.2 hp.2.1
  have hx := (contDiff_re.comp_contDiffOn hw).div hρ hρ0
  have hy := (contDiff_im.comp_contDiffOn hw).div hρ hρ0
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => (p.2.1.im, p.2.2)) S :=
    ((contDiff_im.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hg : ∀ v, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => fderiv ℝ capHeight (p.2.1.im, p.2.2) v) S :=
    fun v => ((contDiff_capHeight.fderiv_right (by simp)).clm_apply
      contDiff_const).comp_contDiffOn ha
  have hk0 : ∀ p ∈ S, 0 < fderiv ℝ capHeight (p.2.1.im, p.2.2) (1, 0) ^ 2 +
      fderiv ℝ capHeight (p.2.1.im, p.2.2) (0, 1) ^ 2 := fun p hp =>
    sq_add_sq_capHeight_pos (capHeight_le_one hp.2.2)
  have hk := (((hg (1, 0)).pow 2).add ((hg (0, 1)).pow 2)).sqrt fun p hp => (hk0 p hp).ne'
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => ‖capPoint p.2‖ - (capPoint p.2).im) S :=
    hρ.sub (contDiff_im.comp_contDiffOn hw)
  have hb := h.contDiff.comp_contDiffOn (hr.prodMk ha)
  have hL : ∀ v, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2)
      (Real.smoothTransition p.1 * (‖capPoint p.2‖ - (capPoint p.2).im), p.2.1.im, p.2.2) v) S :=
    fun v => ((h.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).comp_contDiffOn
      ((hs.mul hr).prodMk ha)
  have hk1 : ∀ p ∈ S, _ := fun p hp => (Real.sqrt_pos.2 (hk0 p hp)).ne'
  have h1 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℂ × ℝ => (1 : ℝ)) S := contDiffOn_const
  refine contDiffOn_rows_mul (contDiffOn_rows_mul (contDiffOn_turnRows hx hy
    ((h1.sub hs).add (hs.mul hk)) ((hs.mul (h1.sub hs)).mul (h1.sub ((hg _).div hk hk1)))
    (hs.mul ((hg _).div hk hk1)).neg ((h1.sub hs).add (hs.mul ((hg _).div hk hk1)))
    fun p hp => (one_sub_add_mul_pos p.1 (Real.sqrt_pos.2 (hk0 p hp))).ne')
    fun i j => ?_) (fun i j => ?_) i j
  · have hc := (h1.sub hs).add (hs.mul (hb.fst.div hρ hρ0))
    have h2 := fun v => (hL v).fst
    have h3 := fun v => (hL v).snd
    fin_cases i <;> fin_cases j
    · exact hc
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact h2 _
    · exact h3 _
    · exact contDiffOn_const
    · exact h2 _
    · exact h3 _
  · fin_cases i <;> fin_cases j
    · exact hy
    · exact hx.neg
    · exact contDiffOn_const
    · exact hx
    · exact hy
    all_goals exact contDiffOn_const

/-- **The derivative of `wrap`.** -/
theorem IsCapFlow.fderiv_wrap (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16) (h0 : capPoint q ≠ 0)
    (v : ℂ × ℝ) {x y l k c : ℝ} {b L₁ L₂ : ℝ × ℝ}
    (hx : x = (capPoint q).re / ‖capPoint q‖) (hy : y = (capPoint q).im / ‖capPoint q‖)
    (hl : l = fderiv ℝ capHeight (q.1.im, q.2) (v.1.im, v.2)) (hk : k = x * v.1.re + (y - 1) * l)
    (hc : c = (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 / ‖capPoint q‖)
    (hL₁ : L₁ = fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2)
      (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2) (0, 1, 0))
    (hL₂ : L₂ = fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2)
      (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2) (0, 0, 1))
    (hb : b = (v.1.im + k * (capField (q.1.im, q.2)).1) • L₁ +
      (v.2 + k * (capField (q.1.im, q.2)).2) • L₂) :
    fderiv ℝ (wrap Θ) q v = (⟨c * (y * v.1.re - x * l) * y + b.1 * x,
      b.1 * y - c * (y * v.1.re - x * l) * x⟩, b.2) := by
  have hxy := re_sq_add_im_sq h0
  have hρ := norm_pos_iff.2 h0
  rw [← hx, ← hy] at hxy
  rw [eq_div_iff hρ.ne'] at hx hy hc
  -- the derivatives along the line in the direction of `v`
  have h1 := hasDerivAt_add_smul q v
  have h2 : HasDerivAt (fun r : ℝ => ((q + r • v).1.im, (q + r • v).2)) (v.1.im, v.2) 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1.fst).prodMk h1.snd
  have h3 : HasDerivAt (fun r : ℝ => capPoint (q + r • v)) ⟨v.1.re, l⟩ 0 :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1.fst).prodMk (hl ▸
        (contDiff_capHeight.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2
          (by simp)))
  have h4 : HasDerivAt (fun r : ℝ => ‖capPoint (q + r • v)‖) (x * v.1.re + y * l) 0 := by
    have h5 := h3.norm_sq.sqrt (by simpa using h0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h5
    refine h5.congr_deriv ?_
    rw [zero_smul, add_zero, Complex.inner, mul_div_mul_left _ _ two_ne_zero, div_eq_iff hρ.ne']
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, ← hx, ← hy]
    ring
  have h5 : HasDerivAt (fun r : ℝ => Θ (‖capPoint (q + r • v)‖ - (capPoint (q + r • v)).im)
      ((q + r • v).1.im, (q + r • v).2)) b 0 := by
    refine (HasFDerivAt.comp_hasDerivAt_of_eq (l := fun p : ℝ × ℝ × ℝ => Θ p.1 p.2)
      (f := fun r : ℝ => (‖capPoint (q + r • v)‖ - (capPoint (q + r • v)).im,
        (q + r • v).1.im, (q + r • v).2)) 0 (h.contDiff.differentiable (by simp)
      (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2)).hasFDerivAt ((h4.sub
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h3)).prodMk h2) (by simp)).congr_deriv ?_
    have h6 : ∀ a : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2)
        (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2) (0, a) = a.1 • L₁ + a.2 • L₂ := fun a => by
      rw [hL₁, hL₂, ← map_smul, ← map_smul, ← map_add]
      simp
    have h7 : (x * v.1.re + y * l - l, v.1.im, v.2) =
        k • ((1 : ℝ), (0 : ℝ × ℝ)) + (0, v.1.im, v.2) := by
      simp [hk, sub_mul, add_sub_assoc]
    refine (congrArg _ h7).trans ?_
    rw [map_add, map_smul, h.fderiv_one_zero _ (abs_capHeight_lt hq), h6, h6, hb]
    module
  have h6 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h5).div h4
    (by simpa using h0)
  have h7 : DifferentiableAt ℝ (wrap Θ) q := (h.contDiffOn_wrap.contDiffAt
    (contDiff_capPoint.continuous.isOpen_preimage _ isOpen_ne |>.mem_nhds h0)).differentiableAt
      (by simp)
  refine (h7.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)).unique (((h6.ofReal_comp.mul
    h3).prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h5)).congr_deriv
      (Prod.ext (Complex.ext ?_ ?_) rfl))
  all_goals simp only [Function.comp_apply, zero_smul, add_zero, ContinuousLinearMap.coe_fst',
    Pi.div_apply, ← hc, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  · rw [← hx]
    field_simp
    linear_combination -(c * v.1.re) * hxy
  · rw [← hy]
    field_simp
    linear_combination -(c * l) * hxy

theorem IsCapFlow.fderiv_wrap_eq_sum (h : IsCapFlow Θ) (hq : ‖capPoint q‖ < 1 / 16)
    (h0 : capPoint q ≠ 0) (i : Fin 3) : fderiv ℝ (wrap Θ) q
      ((![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) i) =
        ∑ j, wrapRows Θ (1, q) i j • (![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) j := by
  have h1 := sq_add_sq_capHeight_pos (capHeight_le_one hq)
  have h4 := turnRows_eq (x := (capPoint q).re / ‖capPoint q‖) (y := (capPoint q).im / ‖capPoint q‖)
    (Real.sqrt_pos.2 h1) (Real.sq_sqrt h1.le)
  rw [h.fderiv_wrap hq h0 ((![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) i) rfl rfl rfl
    rfl rfl rfl rfl rfl, fderiv_capHeight_apply, capField]
  simp only [wrapRows, Real.smoothTransition.one, sub_self, zero_add, one_mul, mul_zero, zero_mul,
    h4]
  generalize (capPoint q).re / ‖capPoint q‖ = x
  generalize (capPoint q).im / ‖capPoint q‖ = y
  generalize fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2)
    (0, 1, 0) = L₁
  generalize fderiv ℝ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2) (‖capPoint q‖ - (capPoint q).im, q.1.im, q.2)
    (0, 0, 1) = L₂
  generalize (Θ (‖capPoint q‖ - (capPoint q).im) (q.1.im, q.2)).1 / ‖capPoint q‖ = c
  generalize fderiv ℝ capHeight (q.1.im, q.2) (1, 0) = α
  generalize fderiv ℝ capHeight (q.1.im, q.2) (0, 1) = β
  generalize (α ^ 2 + β ^ 2)⁻¹ = d
  clear h4 h1
  rw [Fin.sum_univ_three]
  fin_cases i <;> refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, -mul_eq_mul_right_iff] <;> ring

/-- **A plane is turned around a line** by a map whose derivative is joined to one by a path of
invertible matrices. -/
theorem exists_wrap : ∃ (ε : ℝ) (χ χ' : ℂ × ℝ → ℂ × ℝ) (M : ℝ × ℂ × ℝ → Matrix (Fin 3) (Fin 3) ℝ),
    let N : Set (ℂ × ℝ) := {q | capPoint q ≠ 0 ∧ ‖capPoint q‖ < ε}
    let N' : Set (ℂ × ℝ) := {q | capHeight (‖q.1‖, q.2) ∈ Ioo 0 ε}
    let e : Fin 3 → ℂ × ℝ := ![(1, 0), (Complex.I, 0), (0, 1)]
    0 < ε ∧ ε ≤ 1 / 8 ∧ ContDiffOn ℝ ∞ χ N ∧ ContDiffOn ℝ ∞ χ' N' ∧ (∀ q ∈ N, χ' (χ q) = q) ∧
    (∀ q ∈ N', χ' q ∈ N ∧ χ (χ' q) = q) ∧ (∀ q ∈ N, ∃ r : ℝ, 0 < r ∧ (χ q).1 = r * capPoint q) ∧
    (∀ q ∈ N, capHeight (‖(χ q).1‖, (χ q).2) = ‖capPoint q‖) ∧
    (∀ q ∈ N, q.1.im < 1 → |q.2| < 2 → χ q = q) ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun p => M p i j) (univ ×ˢ N)) ∧ (∀ t, ∀ q ∈ N, (M (t, q)).det ≠ 0) ∧
    (∀ q ∈ N, M (0, q) = 1) ∧ (∀ t, ∀ q ∈ N, q.1.im < 1 → |q.2| < 2 → M (t, q) = 1) ∧
    ∀ q ∈ N, ∀ i, fderiv ℝ χ q (e i) = ∑ j, M (1, q) i j • e j := by
  obtain ⟨Θ, h⟩ := exists_isCapFlow
  refine ⟨1 / 16, wrap Θ, unwrap Θ, wrapRows Θ, by norm_num, by norm_num,
    h.contDiffOn_wrap.mono fun q hq => hq.1, h.contDiffOn_unwrap.mono fun q hq => ?_,
    fun q hq => h.unwrap_wrap hq.2 hq.1, fun q hq => ?_, fun q hq =>
      ⟨_, div_pos (h.fst_pos hq.2 hq.1) (norm_pos_iff.2 hq.1), rfl⟩, fun q hq => ?_,
    fun q hq => h.wrap_eq hq.2 hq.1, h.contDiffOn_wrapRows,
    fun t q hq => h.det_wrapRows_ne_zero hq.2 hq.1 t, fun q hq => h.wrapRows_zero hq.1,
    fun t q hq h1 h2 => h.wrapRows_eq hq.2 hq.1 h1 h2 t, fun q hq => h.fderiv_wrap_eq_sum hq.2 hq.1⟩
  · exact norm_pos_iff.1 (hq.1.trans_le (capHeight_le _))
  · obtain ⟨h1, h2, h3⟩ := h.wrap_unwrap hq
    exact ⟨⟨h1, h2⟩, h3⟩
  · rw [h.norm_wrap hq.2 hq.1]
    exact h.capHeight_wrap hq.2

end FurtherProofs.PropertyP
