/-
A plane map which carries a point on the axis of a sector to the vertex.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The bend of a sector

On the strip `r > 0`, `|τ| < 1` the bend is an embedding into the plane which is the sector
`r e^{iμτ}` for `r ≥ 9/5` and a small copy of a neighbourhood of `(1, 0)`, brought to the vertex,
for `r ≤ 13/10`.  All its values are small or lie in the sector.  It makes the meridian region of
a circle into a collar of the circle.

## Main definitions

* `HandleCalculus.Cerf.bend η μ`: the bend of size `η` and of the angle `μ`.

## Main results

* `HandleCalculus.Cerf.injOn_bend`, `injective_fderiv_bend`.
* `HandleCalculus.Cerf.norm_bend_lt_or_mem_sector`.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.Cerf

/-- The shift of a bend: `1` up to `13/10`, `0` from `3/2` on. -/
def bendShift (r : ℝ) : ℝ := 1 - smoothTransition ((r - 13 / 10) * 5)

/-- The radius of a bend: `η r` up to `13/10`, `r` from `9/5` on. -/
def bendRadius (η r : ℝ) : ℝ := r * (η + (1 - η) * smoothTransition ((r - 13 / 10) * 2))

/-- The part of the angle of a bend: one half up to `3/2`, all from `9/5` on. -/
def bendAngle (r : ℝ) : ℝ := (1 + smoothTransition ((r - 3 / 2) * (10 / 3))) / 2

/-- The bend of the size `η` of the sector of the angle `μ`. -/
def bend (η μ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (bendRadius η p.1 : ℂ) * Complex.exp ((bendAngle p.1 * p.2 * μ : ℝ) * Complex.I) -
    ((η * bendShift p.1 : ℝ) : ℂ)

theorem contDiff_bendShift : ContDiff ℝ ∞ bendShift :=
  contDiff_const.sub (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))

theorem contDiff_bendRadius (η : ℝ) : ContDiff ℝ ∞ (bendRadius η) :=
  contDiff_id.mul (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))))

theorem contDiff_bendAngle : ContDiff ℝ ∞ bendAngle :=
  (contDiff_const.add (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))).div_const 2

/-- The bend is smooth. -/
theorem contDiff_bend (η μ : ℝ) : ContDiff ℝ ∞ (bend η μ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => bendAngle p.1 * p.2 * μ :=
    ((contDiff_bendAngle.comp contDiff_fst).mul contDiff_snd).mul contDiff_const
  exact ((Complex.ofRealCLM.contDiff.comp ((contDiff_bendRadius η).comp contDiff_fst)).mul
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp).sub
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_bendShift.comp contDiff_fst)))

theorem bendShift_mem (r : ℝ) : bendShift r ∈ Icc (0 : ℝ) 1 :=
  ⟨by have := smoothTransition.le_one ((r - 13 / 10) * 5); unfold bendShift; linarith,
    by have := smoothTransition.nonneg ((r - 13 / 10) * 5); unfold bendShift; linarith⟩

theorem antitone_bendShift : Antitone bendShift := fun a b h =>
  sub_le_sub_left (smoothTransition.monotone (by linarith)) _

theorem bendShift_of_ge {r : ℝ} (h : 3 / 2 ≤ r) : bendShift r = 0 := by
  rw [bendShift, smoothTransition.one_of_one_le (by linarith), sub_self]

theorem bendRadius_pos {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 < r) :
    0 < bendRadius η r := by
  have := smoothTransition.nonneg ((r - 13 / 10) * 2)
  unfold bendRadius
  positivity [sub_nonneg.2 hη1]

theorem bendRadius_le {η r : ℝ} (hη1 : η ≤ 1) (hr : 0 ≤ r) : bendRadius η r ≤ r := by
  refine mul_le_of_le_one_right hr ?_
  nlinarith [smoothTransition.le_one ((r - 13 / 10) * 2),
    smoothTransition.nonneg ((r - 13 / 10) * 2)]

theorem strictMonoOn_bendRadius {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    StrictMonoOn (bendRadius η) (Ioi 0) := fun a ha b _ hab => by
  refine mul_lt_mul hab ?_ ?_ (le_of_lt (lt_trans ha hab))
  · have := smoothTransition.monotone (show (a - 13 / 10) * 2 ≤ (b - 13 / 10) * 2 by linarith)
    nlinarith
  · have := smoothTransition.nonneg ((a - 13 / 10) * 2)
    nlinarith

theorem bendAngle_mem (r : ℝ) : bendAngle r ∈ Icc (1 / 2 : ℝ) 1 := by
  have h1 := smoothTransition.le_one ((r - 3 / 2) * (10 / 3))
  have h2 := smoothTransition.nonneg ((r - 3 / 2) * (10 / 3))
  constructor <;> unfold bendAngle <;> linarith

/-- The angle of a bend stays in the right half plane. -/
theorem abs_bendAngle_le {μ r τ : ℝ} (hμ : |μ| ≤ 1) (hτ : |τ| < 1) :
    |bendAngle r * τ * μ| < π / 2 := by
  obtain ⟨h1, h2⟩ := bendAngle_mem r
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < bendAngle r)]
  have h3 : bendAngle r * |τ| ≤ 1 := mul_le_one₀ h2 (abs_nonneg _) hτ.le
  nlinarith [two_le_pi, pi_gt_three, abs_nonneg μ, mul_nonneg (by linarith : 0 ≤ bendAngle r)
    (abs_nonneg τ)]

theorem bend_re (η μ r τ : ℝ) : (bend η μ (r, τ)).re =
    bendRadius η r * cos (bendAngle r * τ * μ) - η * bendShift r := by
  rw [bend, Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]

theorem bend_im (η μ r τ : ℝ) : (bend η μ (r, τ)).im =
    bendRadius η r * sin (bendAngle r * τ * μ) := by
  rw [bend, Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im,
    sub_zero]

/-- Far from the vertex the bend is the sector. -/
theorem bend_of_ge (η μ : ℝ) {r : ℝ} (h : 9 / 5 ≤ r) (τ : ℝ) :
    bend η μ (r, τ) = (r : ℂ) * Complex.exp ((μ * τ : ℝ) * Complex.I) := by
  have h1 : bendAngle r = 1 := by
    rw [bendAngle, smoothTransition.one_of_one_le (by linarith)]; norm_num
  have h2 : bendRadius η r = r := by
    rw [bendRadius, smoothTransition.one_of_one_le (by linarith)]; ring
  simp [bend, h1, h2, bendShift_of_ge (by linarith : 3 / 2 ≤ r), mul_comm τ μ]

/-- Near `(1, 0)` the bend is small. -/
theorem bend_of_le (η μ : ℝ) {r : ℝ} (h : r ≤ 13 / 10) (τ : ℝ) :
    bend η μ (r, τ) =
      (η : ℂ) * ((r : ℂ) * Complex.exp ((μ * τ / 2 : ℝ) * Complex.I) - 1) := by
  have h1 : bendAngle r = 1 / 2 := by
    rw [bendAngle, smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  have h2 : bendRadius η r = r * η := by
    rw [bendRadius, smoothTransition.zero_of_nonpos (by linarith)]; ring
  have h3 : bendShift r = 1 := by
    rw [bendShift, smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  simp only [bend, h1, h2, h3, show (1 / 2 : ℝ) * τ * μ = μ * τ / 2 by ring]
  push_cast
  ring

/-- The strip on which bends are embeddings. -/
def bendDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ |p.2| < 1}

/-- The bend is injective on the strip. -/
theorem injOn_bend {η μ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0) :
    InjOn (bend η μ) bendDomain := by
  rintro ⟨r, τ⟩ ⟨hr, hτ⟩ ⟨r', τ'⟩ ⟨hr', hτ'⟩ e
  simp only at hr hr' hτ hτ'
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  rw [bend_re, bend_re] at hre
  rw [bend_im, bend_im] at him
  have hθ := abs_lt.1 (abs_bendAngle_le (r := r) hμ hτ)
  have hθ' := abs_lt.1 (abs_bendAngle_le (r := r') hμ hτ')
  have hc := cos_pos_of_mem_Ioo ⟨hθ.1, hθ.2⟩
  have hc' := cos_pos_of_mem_Ioo ⟨hθ'.1, hθ'.2⟩
  have key : ∀ {a b s t : ℝ}, 0 < a → 0 < b → 0 < cos s → 0 < cos t → a < b →
      bendRadius η a * sin s = bendRadius η b * sin t →
      bendRadius η a * cos s - η * bendShift a < bendRadius η b * cos t - η * bendShift b := by
    intro a b s t ha hb hs ht hab hsin
    have h1 := strictMonoOn_bendRadius hη hη1 ha hb hab
    have h2 := bendRadius_pos hη hη1 ha
    have h3 : bendRadius η a * cos s < bendRadius η b * cos t := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity [h2.trans h1]) ?_
      rw [mul_pow, mul_pow, cos_sq', cos_sq']
      have : (bendRadius η a * sin s) ^ 2 = (bendRadius η b * sin t) ^ 2 := by rw [hsin]
      nlinarith [mul_lt_mul h1 h1.le h2 (h2.trans h1).le]
    nlinarith [antitone_bendShift hab.le]
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd hre (key hr hr' hc hc' h him).ne
    · exact h
    · exact absurd hre.symm (key hr' hr hc' hc h him.symm).ne
  subst hrr
  have h := mul_left_cancel₀ (bendRadius_pos hη hη1 hr).ne' him
  have := strictMonoOn_sin.injOn ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ'.1.le, hθ'.2.le⟩ h
  rw [mul_right_cancel₀ hμ0 this |> mul_left_cancel₀ (by linarith [(bendAngle_mem r).1])]

/-- The bend is immersed on the strip. -/
theorem injective_fderiv_bend {η μ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ bendDomain) : Function.Injective (fderiv ℝ (bend η μ) p) := by
  obtain ⟨r, τ⟩ := p
  obtain ⟨hr, hτ⟩ : 0 < r ∧ |τ| < 1 := hp
  set dR := deriv (bendRadius η) r
  set db := deriv bendShift r
  set dm := deriv bendAngle r
  set θ := bendAngle r * τ * μ
  have hR : HasFDerivAt (fun q : ℝ × ℝ => bendRadius η q.1)
      (dR • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, τ) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := bendRadius η) (f := fun q : ℝ × ℝ => q.1) (r, τ)
      ((contDiff_bendRadius η).differentiable (by simp) r).hasDerivAt hasFDerivAt_fst
  have hb : HasFDerivAt (fun q : ℝ × ℝ => η * bendShift q.1)
      (η • db • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, τ) :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := bendShift) (f := fun q : ℝ × ℝ => q.1) (r, τ)
      (contDiff_bendShift.differentiable (by simp) r).hasDerivAt hasFDerivAt_fst).const_mul η
  have hθ : HasFDerivAt (fun q : ℝ × ℝ => bendAngle q.1 * q.2 * μ)
      (μ • (bendAngle r • ContinuousLinearMap.snd ℝ ℝ ℝ +
        τ • dm • ContinuousLinearMap.fst ℝ ℝ ℝ)) (r, τ) :=
    ((HasDerivAt.comp_hasFDerivAt (h₂ := bendAngle) (f := fun q : ℝ × ℝ => q.1) (r, τ)
      (contDiff_bendAngle.differentiable (by simp) r).hasDerivAt hasFDerivAt_fst).mul
      hasFDerivAt_snd).mul_const μ
  have hall := ((Complex.ofRealCLM.hasFDerivAt.comp (r, τ) hR).mul
    (((Complex.ofRealCLM.hasFDerivAt.comp (r, τ) hθ).mul_const Complex.I).cexp)).sub
    (Complex.ofRealCLM.hasFDerivAt.comp (r, τ) hb)
  have hd : fderiv ℝ (bend η μ) (r, τ) = _ := hall.fderiv
  rw [hd]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp at hre him
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at hre him
  set k := μ * (bendAngle r * v.2 + τ * (dm * v.1))
  have hθb := abs_lt.1 (abs_bendAngle_le (r := r) hμ hτ)
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨hθb.1, hθb.2⟩
  have hRp := bendRadius_pos hη hη1 hr
  have hdR : 0 < dR := by
    have h1 : HasDerivAt (fun x => η + (1 - η) * smoothTransition ((x - 13 / 10) * 2))
        ((1 - η) * (deriv smoothTransition ((r - 13 / 10) * 2) * 2)) r := by
      have := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((r - 13 / 10) * 2)).hasDerivAt.comp r
        (((hasDerivAt_id r).sub_const (13 / 10)).mul_const 2)
      simpa using (this.const_mul (1 - η)).const_add η
    have h2 := (hasDerivAt_id' r).mul h1
    rw [show dR = _ from h2.deriv]
    have h3 := smoothTransition.monotone.deriv_nonneg (x := (r - 13 / 10) * 2)
    have h4 := smoothTransition.nonneg ((r - 13 / 10) * 2)
    have h5 := sub_nonneg.2 hη1
    positivity
  have hdb : db ≤ 0 := antitone_bendShift.deriv_nonpos
  have h1 : v.1 * (dR - η * db * cos θ) = 0 := by
    linear_combination (norm := skip) cos θ * hre + sin θ * him
    have := sin_sq_add_cos_sq θ
    linear_combination (-(dR * v.1)) * this
  have hpos : 0 < dR - η * db * cos θ := by
    nlinarith [mul_nonneg (mul_nonneg hη.le (neg_nonneg.2 hdb)) hc.le]
  have hv1 : v.1 = 0 := (mul_eq_zero.1 h1).resolve_right hpos.ne'
  rw [hv1] at him
  simp only [mul_zero, add_zero] at him
  have hm := (bendAngle_mem r).1
  have hv2 : v.2 = 0 := by
    have hc' : cos (bendAngle r * τ * μ) ≠ 0 := hc.ne'
    simpa [hRp.ne', hc', hμ0, (by linarith : bendAngle r ≠ 0)] using him
  exact Prod.ext hv1 hv2

/-- A value of the bend is small or lies in the sector, not much further out than its source. -/
theorem norm_bend_lt_or_mem_sector {η μ δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηδ : η ≤ δ / 8)
    (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0) {r τ : ℝ} (hr : 0 < r) (hτ : |τ| < 1) :
    ‖bend η μ (r, τ)‖ < δ ∨ ∃ R θ : ℝ, 0 < R ∧ (R ≤ r ∨ R < 8) ∧ |θ| < |μ| ∧
      bend η μ (r, τ) = (R : ℂ) * Complex.exp ((θ : ℝ) * Complex.I) := by
  have hRp := bendRadius_pos hη hη1 hr
  have hμp : 0 < |μ| := abs_pos.2 hμ0
  rcases le_or_gt (3 / 2) r with h | h
  · refine .inr ⟨bendRadius η r, bendAngle r * τ * μ, hRp, .inl (bendRadius_le hη1 hr.le), ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_pos (by linarith [(bendAngle_mem r).1] : 0 < bendAngle r)]
      refine mul_lt_of_lt_one_left hμp ((mul_le_of_le_one_left (abs_nonneg _)
        (bendAngle_mem r).2).trans_lt hτ)
    · simp [bend, bendShift_of_ge h]
  have hang : bendAngle r = 1 / 2 := by
    rw [bendAngle, smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  set θ := bendAngle r * τ * μ with hθdef
  have hθ : |θ| < |μ| / 2 := by
    rw [hθdef, hang, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  obtain ⟨hb0, hb1⟩ := bendShift_mem r
  set R := bendRadius η r
  set z := bend η μ (r, τ)
  have hzle : ‖z‖ ≤ R + η := by
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        norm_of_nonneg hRp.le]
    · rw [Complex.norm_real, norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hη.le hb1
  rcases le_or_gt R (δ / 2) with hR | hR
  · exact .inl (by linarith)
  -- the angle grows by less than twice
  have hcos : 1 / 2 ≤ cos θ := by
    have := one_sub_sq_div_two_le_cos (x := θ)
    nlinarith [abs_nonneg θ, sq_abs θ]
  have hre : z.re = R * cos θ - η * bendShift r := bend_re η μ r τ
  have hre0 : 0 < z.re := by rw [hre]; nlinarith
  have hz : 3 / 4 * R ≤ ‖z‖ := by
    have h2 : ‖((R : ℂ) * Complex.exp ((θ : ℝ) * Complex.I))‖ - ‖((η * bendShift r : ℝ) : ℂ)‖
        ≤ ‖z‖ := norm_sub_norm_le _ _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
      norm_of_nonneg hRp.le, norm_of_nonneg (by positivity : 0 ≤ η * bendShift r)] at h2
    nlinarith
  have hzpos : 0 < ‖z‖ := by linarith
  refine .inr ⟨‖z‖, Complex.arg z, hzpos, .inr ?_, ?_, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  · linarith [show R ≤ r from bendRadius_le hη1 hr.le]
  have harg : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre0)
  by_contra hge
  push Not at hge
  have h1 : |μ| ≤ π / 2 := by linarith [two_le_pi]
  have hs : |sin (Complex.arg z)| = sin |Complex.arg z| :=
    abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])
  have hmono : sin |μ| ≤ sin |Complex.arg z| := strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos], h1⟩ ⟨by linarith [pi_pos, abs_nonneg (Complex.arg z)], harg.le⟩ hge
  have hsinθ : |sin θ| = sin |θ| :=
    abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [two_le_pi, abs_nonneg μ])
  have h2 : sin (2 * |θ|) ≤ sin |μ| := strictMonoOn_sin.monotoneOn
    ⟨by linarith [pi_pos, abs_nonneg θ], by linarith⟩ ⟨by linarith [pi_pos], h1⟩ (by linarith)
  have hcos' : cos |θ| = cos θ := cos_abs θ
  rw [sin_two_mul, hcos'] at h2
  rw [← hs, Complex.sin_arg, abs_div, abs_of_pos hzpos, le_div_iff₀ hzpos,
    show z.im = R * sin θ from bend_im η μ r τ, abs_mul, abs_of_pos hRp, hsinθ] at hmono
  have hsθ : 0 ≤ sin |θ| :=
    sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [two_le_pi])
  have hcos2 : 3 / 4 ≤ cos θ := by
    have := one_sub_sq_div_two_le_cos (x := θ)
    nlinarith [abs_nonneg θ, sq_abs θ]
  rcases hsθ.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at hmono
    have : 0 < sin |μ| := sin_pos_of_pos_of_lt_pi hμp (by linarith [pi_pos])
    nlinarith
  · have hμs : 0 ≤ sin |μ| :=
      sin_nonneg_of_nonneg_of_le_pi hμp.le (by linarith [pi_pos])
    nlinarith [mul_le_mul h2 hz (by linarith) hμs, mul_le_mul_of_nonneg_left hcos2 h0.le,
      mul_pos hRp h0]

end HandleCalculus.Cerf

end
