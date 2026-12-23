/-
The radial functions that open the circles of the standard surface into the plane.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Radial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Opening the circles of the standard surface

In the collar of one circle the squared height of the standard surface is the edge less a bump of
the factor `f` of the circle, and the height `h` is a coordinate across the circle where the
radius is not one.  The two radii below are functions of `f` and `h` which are regular on the
surface up to the circle, increase, respectively decrease, with `f` on the surface, and are the
old radius away from the collar.  The radius at the outer circle is, next to it, a multiple of the
exponential of the height alone, so that the lower sheet continues the upper one by an inversion.

## Main definitions

* `FloerTheory.AbsoluteGrading.Planar.collarHeight f h`: one less the height in units of its largest
  value, written without square root.
* `FloerTheory.AbsoluteGrading.Planar.holeRadius`, `rimRadius`: the two radii.

## Main results

* `FloerTheory.AbsoluteGrading.Planar.collarHeight_eq`: its value on the surface.
* `FloerTheory.AbsoluteGrading.Planar.exists_hasDerivAt_holeRadius`,
  `exists_hasDerivAt_rimRadius`: the signs of the partial derivatives.
* `FloerTheory.AbsoluteGrading.Planar.holeRadius_lt`, `rimRadius_lt`: monotonicity on the surface.
-/

open Set Real Canon.HandlebodyProfile
open scoped ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading.Planar

/-- The largest height is positive. -/
theorem sqrt_edge_pos : 0 < √edge := sqrt_pos.2 edge_pos

/-- The bump over the height shifted by its largest value, in units of that value. -/
def collarHeight (f h : ℝ) : ℝ := bump (1 - 2 * f) / ((h + √edge) * √edge)

/-- The opened radius at a hole. -/
def holeRadius (f h : ℝ) : ℝ := √(1 + f - collarHeight f h / 2)

/-- The blend to the radius of the outer circle. -/
def rimBlend (f : ℝ) : ℝ := 1 - smoothTransition (8 * f - 1)

/-- The opened radius at the outer circle of radius `R`. -/
def rimRadius (R f h : ℝ) : ℝ :=
  ((1 - rimBlend f) * √(R ^ 2 - f) + rimBlend f * R) * exp (collarHeight f h)

variable {f f' h R : ℝ}

/-- Away from the collar it vanishes. -/
theorem collarHeight_of_half_le (hf : 1 / 2 ≤ f) (h : ℝ) : collarHeight f h = 0 := by
  rw [collarHeight, bump_of_nonpos (by linarith), zero_div]

/-- Above minus the largest height it is not negative. -/
theorem collarHeight_nonneg (hh : -√edge < h) : 0 ≤ collarHeight f h :=
  div_nonneg (bump_nonneg _) (mul_nonneg (by linarith) sqrt_edge_pos.le)

/-- **On the surface** it is one less the height in units of the largest. -/
theorem collarHeight_eq (hh : -√edge < h) (e : h ^ 2 = edge - bump (1 - 2 * f)) :
    collarHeight f h = 1 - h / √edge := by
  have hs := sqrt_edge_pos
  have h2 := sq_sqrt edge_pos.le
  rw [collarHeight, div_eq_iff (mul_ne_zero (by linarith) hs.ne'), sub_mul, one_mul,
    ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hs.ne']
  linear_combination e - h2

/-- From zero on and above height zero it is at most one. -/
theorem collarHeight_le_one (hf : 0 ≤ f) (hh : 0 ≤ h) : collarHeight f h ≤ 1 := by
  have hs := sqrt_edge_pos
  rw [collarHeight, div_le_one (by positivity)]
  have hb : bump (1 - 2 * f) ≤ edge := monotone_bump (by linarith)
  nlinarith [mul_self_sqrt edge_pos.le, mul_nonneg hh hs.le]

/-- It is smooth. -/
theorem contDiffAt_collarHeight (hh : -√edge < h) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => collarHeight p.1 p.2) (f, h) :=
  (contDiff_bump.comp (by fun_prop)).contDiffAt.div (by fun_prop)
    (mul_ne_zero (show h + √edge ≠ 0 by linarith) sqrt_edge_pos.ne')

/-- Its two partial derivatives, not positive, and negative in the collar. -/
theorem exists_hasDerivAt_collarHeight (hh : -√edge < h) : ∃ u v : ℝ,
    HasDerivAt (collarHeight · h) u f ∧ HasDerivAt (collarHeight f ·) v h ∧ u ≤ 0 ∧ v ≤ 0 ∧
      (f < 1 / 2 → u < 0 ∧ v < 0) := by
  have hs := sqrt_edge_pos
  have hd : 0 < (h + √edge) * √edge := mul_pos (by linarith) hs
  have hb : HasDerivAt (fun x => bump (1 - 2 * x)) (deriv bump (1 - 2 * f) * -2) f := by
    refine ((contDiff_bump.differentiable (by simp)) _).hasDerivAt.comp f ?_
    simpa using ((hasDerivAt_id f).const_mul 2).const_sub 1
  have h0 : 0 ≤ deriv bump (1 - 2 * f) := monotone_bump.deriv_nonneg
  refine ⟨_, _, hb.div_const _, ((((hasDerivAt_id h).add_const (√edge)).mul_const (√edge)).inv
    hd.ne').const_mul (bump (1 - 2 * f)) |>.congr_of_eventuallyEq ?_, ?_, ?_, fun hf => ⟨?_, ?_⟩⟩
  · exact Filter.Eventually.of_forall fun x => by simp [collarHeight, div_eq_mul_inv]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  · refine mul_nonpos_of_nonneg_of_nonpos (bump_nonneg _) (div_nonpos_of_nonpos_of_nonneg ?_
      (sq_nonneg _))
    linarith
  · exact div_neg_of_neg_of_pos (by linarith [deriv_bump_pos (show 0 < 1 - 2 * f by linarith)]) hd
  · refine mul_neg_of_pos_of_neg (bump_pos (by linarith)) (div_neg_of_neg_of_pos ?_ (by positivity))
    linarith

/-! ### At a hole -/

/-- Its square is at least one half. -/
theorem half_le_holeRadius_sq (hf : 0 ≤ f) (hh : 0 ≤ h) :
    1 / 2 ≤ 1 + f - collarHeight f h / 2 := by
  linarith [collarHeight_le_one hf hh]

/-- Away from the collar it is the old radius. -/
theorem holeRadius_of_half_le (hf : 1 / 2 ≤ f) (h : ℝ) : holeRadius f h = √(1 + f) := by
  simp [holeRadius, collarHeight_of_half_le hf]

/-- It is positive. -/
theorem holeRadius_pos (hf : 0 ≤ f) (hh : 0 ≤ h) : 0 < holeRadius f h :=
  sqrt_pos.2 (by linarith [half_le_holeRadius_sq hf hh])

/-- It is smooth up to the circle. -/
theorem contDiffAt_holeRadius (hf : 0 ≤ f) (hh : 0 ≤ h) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => holeRadius p.1 p.2) (f, h) :=
  ((contDiffAt_const.add contDiffAt_fst).sub
    ((contDiffAt_collarHeight (by linarith [sqrt_edge_pos])).div_const 2)).sqrt
      (show 1 + f - collarHeight f h / 2 ≠ 0 by linarith [half_le_holeRadius_sq hf hh])

/-- **It grows with both**: strictly with the factor, and with the height in the collar. -/
theorem exists_hasDerivAt_holeRadius (hf : 0 ≤ f) (hh : 0 ≤ h) : ∃ u v : ℝ,
    HasDerivAt (holeRadius · h) u f ∧ HasDerivAt (holeRadius f ·) v h ∧ 0 < u ∧ 0 ≤ v ∧
      (f < 1 / 2 → 0 < v) := by
  obtain ⟨u, v, hu, hv, hu0, hv0, hneg⟩ :=
    exists_hasDerivAt_collarHeight (f := f) (h := h) (by linarith [sqrt_edge_pos])
  have h2 := half_le_holeRadius_sq hf hh
  have hs : 0 < √(1 + f - collarHeight f h / 2) := sqrt_pos.2 (by linarith)
  refine ⟨_, _, (((hasDerivAt_id f).const_add 1).sub (hu.div_const 2)).sqrt (by simp; linarith),
    ((hv.div_const 2).const_sub (1 + f)).sqrt (by linarith), ?_, ?_, fun hf2 => ?_⟩
  · exact div_pos (by linarith) (by simpa using hs)
  · exact div_nonneg (by linarith) (by simp)
  · exact div_pos (by linarith [(hneg hf2).2]) (by simpa using hs)

/-- **On the surface it grows with the factor.** -/
theorem holeRadius_lt (hf : 0 ≤ f) (hff : f < f') {h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (e : h ^ 2 = edge - bump (1 - 2 * f)) (e' : h' ^ 2 = edge - bump (1 - 2 * f')) :
    holeRadius f h < holeRadius f' h' := by
  have hs := sqrt_edge_pos
  have hle : h ≤ h' := by
    have : bump (1 - 2 * f') ≤ bump (1 - 2 * f) := monotone_bump (by linarith)
    nlinarith
  refine sqrt_lt_sqrt (by linarith [half_le_holeRadius_sq hf hh]) ?_
  rw [collarHeight_eq (by linarith) e, collarHeight_eq (by linarith) e']
  have : h / √edge ≤ h' / √edge := div_le_div_of_nonneg_right hle hs.le
  linarith

/-! ### At the outer circle -/

/-- The blend is between zero and one. -/
theorem rimBlend_mem (f : ℝ) : rimBlend f ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

/-- Next to the circle the blend is one. -/
theorem rimBlend_of_le (hf : f ≤ 1 / 8) : rimBlend f = 1 := by
  rw [rimBlend, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- Inside it vanishes. -/
theorem rimBlend_of_ge (hf : 1 / 4 ≤ f) : rimBlend f = 0 := by
  rw [rimBlend, smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The blended radius, before the exponential, is positive. -/
theorem rimMix_pos (hR : 1 ≤ R) (hf' : f < R ^ 2) :
    0 < (1 - rimBlend f) * √(R ^ 2 - f) + rimBlend f * R := by
  have hs := sqrt_pos.2 (sub_pos.2 hf')
  obtain ⟨h0, h1⟩ := rimBlend_mem f
  rcases h0.eq_or_lt with e | e
  · simpa [← e] using hs
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hs.le]

/-- Next to the circle it depends on the collar height alone. -/
theorem rimRadius_of_le (hf : f ≤ 1 / 8) (h : ℝ) :
    rimRadius R f h = R * exp (collarHeight f h) := by
  simp [rimRadius, rimBlend_of_le hf]

/-- Away from the collar it is the old radius. -/
theorem rimRadius_of_half_le (hf : 1 / 2 ≤ f) (h : ℝ) : rimRadius R f h = √(R ^ 2 - f) := by
  simp [rimRadius, collarHeight_of_half_le hf, rimBlend_of_ge (by linarith : 1 / 4 ≤ f)]

/-- It is positive. -/
theorem rimRadius_pos (hR : 1 ≤ R) (hf' : f < R ^ 2) : 0 < rimRadius R f h :=
  mul_pos (rimMix_pos hR hf') (exp_pos _)

/-- It is smooth. -/
theorem contDiffAt_rimRadius (hh : -√edge < h) (hf' : f < R ^ 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rimRadius R p.1 p.2) (f, h) := by
  have hb : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rimBlend p.1) (f, h) :=
    (contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop))).contDiffAt
  exact (((contDiffAt_const.sub hb).mul ((contDiffAt_const.sub contDiffAt_fst).sqrt
    (show R ^ 2 - f ≠ 0 by linarith))).add (hb.mul contDiffAt_const)).mul
      (contDiffAt_collarHeight hh).exp

/-- The blended radius does not grow with the factor. -/
theorem rimMix_antitone (hR : 1 ≤ R) (hf : 0 ≤ f) (hff : f ≤ f') :
    (1 - rimBlend f') * √(R ^ 2 - f') + rimBlend f' * R ≤
      (1 - rimBlend f) * √(R ^ 2 - f) + rimBlend f * R := by
  have hs : √(R ^ 2 - f') ≤ √(R ^ 2 - f) := sqrt_le_sqrt (by linarith)
  have hsR : √(R ^ 2 - f) ≤ R := (sqrt_le_sqrt (by linarith)).trans (sqrt_sq (by linarith)).le
  have hb : rimBlend f' ≤ rimBlend f :=
    sub_le_sub_left (smoothTransition.monotone (by linarith)) 1
  nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.2 (rimBlend_mem f').2),
    mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hsR)]

/-- **It falls with the factor, and with the height** in the collar. -/
theorem exists_hasDerivAt_rimRadius (hR : 1 ≤ R) (hf : 0 ≤ f) (hf' : f < R ^ 2)
    (hh : -√edge < h) : ∃ u v : ℝ, HasDerivAt (rimRadius R · h) u f ∧
      HasDerivAt (rimRadius R f ·) v h ∧ u < 0 ∧ v ≤ 0 ∧ (f < 1 / 2 → v < 0) := by
  obtain ⟨u, v, hu, hv, hu0, hv0, hneg⟩ := exists_hasDerivAt_collarHeight (f := f) hh
  have hm := rimMix_pos hR hf'
  have hsq := ((hasDerivAt_id f).const_sub (R ^ 2)).sqrt (show R ^ 2 - f ≠ 0 by linarith)
  have hst : DifferentiableAt ℝ (fun x => smoothTransition (8 * x - 1)) f :=
    (smoothTransition.contDiff.differentiable (by simp) (n := ∞)).comp (by fun_prop) f
  set σ := deriv (fun x => smoothTransition (8 * x - 1)) f
  have hσ : 0 ≤ σ := Monotone.deriv_nonneg fun a b hab => smoothTransition.monotone (by linarith)
  have hb : HasDerivAt rimBlend (-σ) f := hst.hasDerivAt.const_sub 1
  have hmix := ((hb.const_sub 1).fun_mul hsq).fun_add (hb.mul_const R)
  set w := (- -σ) * √(R ^ 2 - f) + (1 - rimBlend f) * (-1 / (2 * √(R ^ 2 - id f))) + -σ * R
    with hw
  have hsR : √(R ^ 2 - f) ≤ R := (sqrt_le_sqrt (by linarith)).trans (sqrt_sq (by linarith)).le
  have hss : 0 < √(R ^ 2 - f) := sqrt_pos.2 (by linarith)
  have hw0 : w ≤ 0 ∧ (rimBlend f < 1 → w < 0) := by
    have h1 : (-1 : ℝ) / (2 * √(R ^ 2 - id f)) < 0 := div_neg_of_neg_of_pos (by norm_num) (by simpa)
    exact ⟨by nlinarith [mul_nonneg hσ (sub_nonneg.2 hsR),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (rimBlend_mem f).2) h1.le], fun hlt => by
      nlinarith [mul_nonneg hσ (sub_nonneg.2 hsR), mul_neg_of_pos_of_neg (sub_pos.2 hlt) h1]⟩
  refine ⟨w * exp (collarHeight f h) + _ * (exp (collarHeight f h) * u), _,
    hmix.fun_mul hu.exp, hv.exp.const_mul _, ?_, ?_, fun hf2 => ?_⟩
  · have he := exp_pos (collarHeight f h)
    rcases lt_or_ge f (1 / 2) with hlt | hge
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hw0.1 he.le)
        (mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg he (hneg hlt).1))
    · exact add_neg_of_neg_of_nonpos
        (mul_neg_of_neg_of_pos (hw0.2 (by rw [rimBlend_of_ge (by linarith)]; norm_num)) he)
        (mul_nonpos_of_nonneg_of_nonpos hm.le (mul_nonpos_of_nonneg_of_nonpos he.le hu0))
  · exact mul_nonpos_of_nonneg_of_nonpos hm.le (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hv0)
  · exact mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg (exp_pos _) (hneg hf2).2)

/-- **On the surface it falls with the factor.** -/
theorem rimRadius_lt (hR : 1 ≤ R) (hf : 0 ≤ f) (hff : f < f') (hf' : f' < R ^ 2) {h' : ℝ}
    (hh : 0 ≤ h) (hh' : 0 ≤ h') (e : h ^ 2 = edge - bump (1 - 2 * f))
    (e' : h' ^ 2 = edge - bump (1 - 2 * f')) : rimRadius R f' h' < rimRadius R f h := by
  have hs := sqrt_edge_pos
  have hm := rimMix_antitone hR hf hff.le
  have hle : h ≤ h' := by
    have : bump (1 - 2 * f') ≤ bump (1 - 2 * f) := monotone_bump (by linarith)
    nlinarith
  rcases lt_or_ge f (1 / 2) with hlt | hge
  · have hb : bump (1 - 2 * f') < bump (1 - 2 * f) := by
      rcases le_or_gt (1 - 2 * f') 0 with h0 | h0
      · rw [bump_of_nonpos h0]
        exact bump_pos (by linarith)
      · exact strictMonoOn_bump (mem_Ici.2 h0.le) (mem_Ici.2 (by linarith)) (by linarith)
    have hlt' : h < h' := lt_of_le_of_ne hle fun eq => by subst eq; linarith
    have hc : collarHeight f' h' < collarHeight f h := by
      rw [collarHeight_eq (by linarith) e, collarHeight_eq (by linarith) e']
      linarith [div_lt_div_of_pos_right hlt' hs]
    exact (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_lt
      (mul_lt_mul_of_pos_left (exp_lt_exp.2 hc) (rimMix_pos hR (by linarith)))
  · rw [rimRadius_of_half_le hge, rimRadius_of_half_le (by linarith)]
    exact sqrt_lt_sqrt (by linarith) (by linarith)

end FloerTheory.AbsoluteGrading.Planar
