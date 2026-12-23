/-
A ball around the band of an edge in which the band is the one that fission cuts.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.Clasper.NullExample
import Canon.Lemmas.FurtherTheory.ClasperFission.QuarterTurn

/-!
# The ball of an edge

The space is mapped into the open box around the standard band, so that `fissionBand` goes to the
part of the band in it.  The half turn of the band exchanges the two circles of the Hopf link.

## Main definitions and results

* `FurtherTheory.ClasperFission.edgeBall`: the map.
* `FurtherTheory.ClasperFission.smoothPosAt_edgeBall`, `injective_edgeBall`.
* `FurtherTheory.ClasperFission.edgeBall_mem_stdBand_iff`: the band.
-/

open Set Clasper FiniteTypeFoundations
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.ClasperFission

/-- The place along the band of the edge. -/
def ballProfile (x : ℝ) : ℝ := 13 / 5 + capBetween (11 / 20) (1 / 25) ((-x - 1 / 2) / 4)

theorem hasDerivAt_ballProfile (x : ℝ) : ∃ d < 0, HasDerivAt ballProfile d x := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_capBetween (a := 11 / 20) (η := 1 / 25) (by norm_num)
    (by norm_num) ((-x - 1 / 2) / 4)
  have h1 : HasDerivAt (fun x : ℝ => (-x - 1 / 2) / 4) (-1 / 4) x :=
    ((hasDerivAt_neg x).sub_const _).div_const 4
  exact ⟨d * (-1 / 4), by linarith, (HasDerivAt.comp x h h1).const_add _⟩

theorem contDiff_capBetween {a η : ℝ} : ContDiff ℝ ∞ (capBetween a η) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => ((contDiffAt_capAbove η contDiffAt_const contDiffAt_id).sub
    (contDiffAt_capAbove η contDiffAt_const contDiffAt_id.neg)).sub contDiffAt_id

theorem strictMono_capBetween {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) : StrictMono (capBetween a η) :=
  strictMono_of_hasDerivAt_pos (fun x => (exists_hasDerivAt_capBetween ha hη x).choose_spec.2)
    fun x => (exists_hasDerivAt_capBetween ha hη x).choose_spec.1

/-- The first axis is turned along the band and reversed. -/
def ballFrame (p : ℝ × ℂ) : ℝ × ℂ :=
  (21 / 40 * p.2.im, ((-p.1 : ℝ) : ℂ) + ((-(21 / 40 * p.2.re) : ℝ) : ℂ) * Complex.I)

theorem smoothPosAt_ballFrame (p : ℝ × ℂ) : SmoothPosAt ballFrame p := by
  have hc : ContDiff ℝ ∞ ballFrame :=
    (contDiff_const.mul (contDiff_complex_im.comp contDiff_snd)).prodMk
      ((contDiff_complex_ofReal.comp contDiff_fst.neg).add ((contDiff_complex_ofReal.comp
        (contDiff_const.mul (contDiff_complex_re.comp contDiff_snd)).neg).mul contDiff_const))
  refine ⟨hc.contDiffAt, ?_⟩
  have h₀ : HasDerivAt (fun t : ℝ => ballFrame (t, p.2)) (0, -1) p.1 := by
    have h := ((hasDerivAt_id p.1).neg.ofReal_comp).add_const
      (((-(21 / 40 * p.2.re) : ℝ) : ℂ) * Complex.I)
    refine (((hasDerivAt_const p.1 (21 / 40 * p.2.im)).prodMk h).congr_deriv
      ?_).congr_of_eventuallyEq ?_
    · simp
    · exact .of_forall fun t => by simp [ballFrame]
  have h₁ : HasDerivAt (fun t : ℝ => ballFrame (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I))
      (0, ((-(21 / 40) : ℝ) : ℂ) * Complex.I) p.2.re := by
    have h := ((((hasDerivAt_id p.2.re).const_mul (21 / 40)).neg.ofReal_comp).mul_const
      Complex.I).const_add ((-p.1 : ℝ) : ℂ)
    refine (((hasDerivAt_const p.2.re (21 / 40 * p.2.im)).prodMk h).congr_deriv
      ?_).congr_of_eventuallyEq ?_
    · simp
    · exact .of_forall fun t => by simp [ballFrame]
  have h₂ : HasDerivAt (fun t : ℝ => ballFrame (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I))
      (21 / 40, 0) p.2.im := by
    have h := (hasDerivAt_id p.2.im).const_mul (21 / 40 : ℝ)
    refine ((h.prodMk (hasDerivAt_const p.2.im (((-p.1 : ℝ) : ℂ) +
      ((-(21 / 40 * p.2.re) : ℝ) : ℂ) * Complex.I))).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
    · exact .of_forall fun t => by simp [ballFrame]
  rw [det_fderiv_of_hasDerivAt (hc.differentiable (by simp) p) h₀ h₁ h₂]
  norm_num

theorem injective_ballFrame : Function.Injective ballFrame := fun p q h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
  have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
  simp only [ballFrame, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I] at h1 h2 h3
  exact prod_complex_ext (by linarith) (by linarith) (by linarith)

/-- The ball around the band of an edge. -/
def edgeBall : ℝ × ℂ → ℝ × ℂ :=
  updIm (fun q => capBetween (43 / 20) (1 / 25) q.2.im) ∘
    updFst (fun q => capBetween (19 / 20) (1 / 25) q.1) ∘ quarterTurn ballProfile ∘ ballFrame

theorem edgeBall_fst (p : ℝ × ℂ) : (edgeBall p).1 = capBetween (19 / 20) (1 / 25)
    (21 / 40 * (p.2.im * Real.cos (quarterAngle p.1) + p.2.re * Real.sin (quarterAngle p.1))) := by
  simp only [edgeBall, Function.comp_apply, updIm_fst, updFst_fst, quarterTurn, ballFrame,
    re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, neg_neg]
  congr 1
  ring

theorem edgeBall_snd_re (p : ℝ × ℂ) :
    (edgeBall p).2.re = 13 / 5 + capBetween (11 / 20) (1 / 25) ((p.1 - 1 / 2) / 4) := by
  simp only [edgeBall, Function.comp_apply, updIm_snd_re, updFst_snd, quarterTurn_snd_re, ballFrame,
    re_ofReal_add_ofReal_mul_I, ballProfile, neg_neg]

theorem edgeBall_snd_im (p : ℝ × ℂ) : (edgeBall p).2.im = capBetween (43 / 20) (1 / 25)
    (21 / 40 * (p.2.re * Real.cos (quarterAngle p.1) - p.2.im * Real.sin (quarterAngle p.1))) := by
  simp only [edgeBall, Function.comp_apply, updIm_snd_im, updFst_snd, quarterTurn_snd_im, ballFrame,
    re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, neg_neg]
  congr 1
  ring

theorem smoothPosAt_edgeBall (p : ℝ × ℂ) : SmoothPosAt edgeBall p := by
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := contDiff_complex_im.comp contDiff_snd
  have h1 : ∀ q, SmoothPosAt (updIm fun q => capBetween (43 / 20) (1 / 25) q.2.im) q := fun q => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_capBetween (a := 43 / 20) (η := 1 / 25) (by norm_num)
      (by norm_num) q.2.im
    exact smoothPosAt_updIm_of_hasDerivAt hd (contDiff_capBetween.comp him).contDiffAt
      (by simpa using h)
  have h2 : ∀ q : ℝ × ℂ, SmoothPosAt (updFst fun q => capBetween (19 / 20) (1 / 25) q.1) q :=
    fun q => by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_capBetween (a := 19 / 20) (η := 1 / 25) (by norm_num)
        (by norm_num) q.1
      exact smoothPosAt_updFst_of_hasDerivAt hd (contDiff_capBetween.comp contDiff_fst).contDiffAt h
  have h3 : ContDiff ℝ ∞ ballProfile := contDiff_const.add (contDiff_capBetween.comp
    ((contDiff_neg.sub contDiff_const).div_const 4))
  refine (h1 _).comp ((h2 _).comp ((smoothPosAt_quarterTurn h3 ?_).comp (smoothPosAt_ballFrame p)))
  obtain ⟨d, hd, h⟩ := hasDerivAt_ballProfile (ballFrame p).2.re
  exact h.deriv ▸ hd

theorem injective_edgeBall : Function.Injective edgeBall := by
  have hc : ∀ {a : ℝ}, 0 ≤ a → Function.Injective (capBetween a (1 / 25)) := fun ha =>
    (strictMono_capBetween ha (by norm_num)).injective
  have hP : Function.Injective ballProfile := fun x y h => by
    have := hc (by norm_num) (add_left_cancel h)
    linarith
  refine Function.Injective.comp (fun p q h => ?_) (Function.Injective.comp (fun p q h => ?_)
    ((injective_quarterTurn hP).comp injective_ballFrame))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
    have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
    simp only [updIm_fst, updIm_snd_re, updIm_snd_im] at h1 h2 h3
    exact prod_complex_ext h1 h2 (hc (by norm_num) h3)
  · exact Prod.ext (hc (by norm_num) (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- The ball lies in the open box of the band. -/
theorem edgeBall_mem (p : ℝ × ℂ) : |(edgeBall p).1| < 1 ∧ 2 < (edgeBall p).2.re ∧
    (edgeBall p).2.re < 16 / 5 ∧ |(edgeBall p).2.im| < 11 / 5 := by
  have h : ∀ {a : ℝ} (x : ℝ), 0 ≤ a → |capBetween a (1 / 25) x| ≤ a + 1 / 25 := fun x ha =>
    (abs_capBetween_le ha (by norm_num)).1
  have h1 := abs_le.1 (h (a := 11 / 20) ((p.1 - 1 / 2) / 4) (by norm_num))
  rw [edgeBall_fst, edgeBall_snd_re, edgeBall_snd_im]
  exact ⟨(h _ (by norm_num)).trans_lt (by norm_num), by linarith, by linarith,
    (h _ (by norm_num)).trans_lt (by norm_num)⟩

/-- The half turn of the ball that exchanges the two ends of the band. -/
def ballTurn (p : ℝ × ℂ) : ℝ × ℂ := (1 - p.1, (p.2.im : ℂ) + (p.2.re : ℂ) * Complex.I)

theorem edgeBall_ballTurn (p : ℝ × ℂ) : edgeBall (ballTurn p) = stdFlip false (edgeBall p) := by
  have h : quarterAngle (ballTurn p).1 = Real.pi / 2 - quarterAngle p.1 := quarterAngle_one_sub _
  refine prod_complex_ext ?_ ?_ ?_
  · show _ = (edgeBall p).1
    rw [edgeBall_fst, edgeBall_fst, h, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    simp only [ballTurn, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    congr 1
    ring
  · have e : ((ballTurn p).1 - 1 / 2) / 4 = -((p.1 - 1 / 2) / 4) := by
      simp only [ballTurn]
      ring
    have e' : (stdFlip false (edgeBall p)).2.re = 26 / 5 - (edgeBall p).2.re := by simp [stdFlip]
    rw [e', edgeBall_snd_re, edgeBall_snd_re, e, capBetween_neg]
    ring
  · have e' : (stdFlip false (edgeBall p)).2.im = -(edgeBall p).2.im := by simp [stdFlip]
    rw [e', edgeBall_snd_im, edgeBall_snd_im, h, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      ← capBetween_neg]
    simp only [ballTurn, re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    congr 1
    ring

theorem mem_fissionBand_iff (p : ℝ × ℂ) : modelToEuclidean p ∈ fissionBand ↔
    ∃ u ∈ Icc (-4 : ℝ) 4, p.2.re = u * Real.cos (quarterAngle p.1) ∧
      p.2.im = -(u * Real.sin (quarterAngle p.1)) := by
  rw [modelToEuclidean_eq]
  exact Iff.rfl

/-- The band in the ball. -/
theorem edgeBall_mem_stdBand_iff (p : ℝ × ℂ) :
    edgeBall p ∈ stdBand ↔ modelToEuclidean p ∈ fissionBand := by
  have hsq := Real.sin_sq_add_cos_sq (quarterAngle p.1)
  have hm := strictMono_capBetween (a := 43 / 20) (η := 1 / 25) (by norm_num) (by norm_num)
  have e : capBetween (43 / 20) (1 / 25) (21 / 10) = 21 / 10 :=
    capBetween_of_abs_le (by norm_num) (by norm_num [abs_le])
  have hw : ∀ v, |capBetween (43 / 20) (1 / 25) v| ≤ 21 / 10 ↔ |v| ≤ 21 / 10 := fun v => by
    have h1 := hm.le_iff_le (a := v) (b := 21 / 10)
    have h2 := hm.le_iff_le (a := -(21 / 10)) (b := v)
    rw [e] at h1
    rw [capBetween_neg, e] at h2
    rw [abs_le, abs_le, h1, h2]
  have h0 : ∀ v, capBetween (19 / 20) (1 / 25) v = 0 ↔ v = 0 := fun v => by
    have h1 := (strictMono_capBetween (a := 19 / 20) (η := 1 / 25) (by norm_num)
      (by norm_num)).injective.eq_iff (a := v) (b := 0)
    rwa [capBetween_of_abs_le (x := 0) (by norm_num) (by norm_num)] at h1
  obtain ⟨-, h2, h3, -⟩ := edgeBall_mem p
  rw [mem_fissionBand_iff]
  constructor
  · rintro ⟨h1, -, -, h4⟩
    rw [edgeBall_fst, h0] at h1
    rw [edgeBall_snd_im, hw, abs_le] at h4
    refine ⟨p.2.re * Real.cos (quarterAngle p.1) - p.2.im * Real.sin (quarterAngle p.1),
      ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · linear_combination -p.2.re * hsq + 40 / 21 * Real.sin (quarterAngle p.1) * h1
    · linear_combination -p.2.im * hsq + 40 / 21 * Real.cos (quarterAngle p.1) * h1
  · rintro ⟨u, hu, h1, h4⟩
    refine ⟨?_, h2.le, h3.le, ?_⟩
    · rw [edgeBall_fst, h0, h1, h4]
      ring
    · have e1 : 21 / 40 * (p.2.re * Real.cos (quarterAngle p.1) -
          p.2.im * Real.sin (quarterAngle p.1)) = 21 / 40 * u := by
        rw [h1, h4]
        linear_combination 21 / 40 * u * hsq
      rw [edgeBall_snd_im, hw, e1, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The middle part of the band lies in the ball. -/
theorem exists_edgeBall_eq {q : ℝ × ℂ} (hq : q ∈ stdBand) (h : 41 / 20 < q.2.re)
    (h' : q.2.re < 63 / 20) : ∃ p, edgeBall p = q := by
  obtain ⟨h1, -, -, h4⟩ := hq
  rw [abs_le] at h4
  set x := 1 / 2 + 4 * (q.2.re - 13 / 5) with hx
  set u := 40 / 21 * q.2.im with hu
  set A := quarterAngle x with hA
  have hsq := Real.sin_sq_add_cos_sq A
  set p : ℝ × ℂ := (x, ((u * Real.cos A : ℝ) : ℂ) + ((-(u * Real.sin A) : ℝ) : ℂ) * Complex.I)
    with hp
  have hre : p.2.re = u * Real.cos A := re_ofReal_add_ofReal_mul_I _ _
  have him : p.2.im = -(u * Real.sin A) := im_ofReal_add_ofReal_mul_I _ _
  refine ⟨p, prod_complex_ext ?_ ?_ ?_⟩
  · rw [edgeBall_fst, hre, him, h1, ← hA]
    have : (21 / 40 * (-(u * Real.sin A) * Real.cos A + u * Real.cos A * Real.sin A) : ℝ) = 0 := by
      ring
    rw [this, capBetween_of_abs_le (by norm_num) (by norm_num)]
  · rw [edgeBall_snd_re]
    have : (p.1 - 1 / 2) / 4 = q.2.re - 13 / 5 := by
      show (x - 1 / 2) / 4 = _
      rw [hx]
      ring
    rw [this, capBetween_of_abs_le (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · rw [edgeBall_snd_im, hre, him, ← hA]
    have : (21 / 40 * (u * Real.cos A * Real.cos A - -(u * Real.sin A) * Real.sin A) : ℝ) =
        q.2.im := by
      linear_combination 21 / 40 * u * hsq + 21 / 40 * hu
    rw [this, capBetween_of_abs_le (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)]

end FurtherTheory.ClasperFission

end
