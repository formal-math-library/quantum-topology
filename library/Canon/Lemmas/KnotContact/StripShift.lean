/-
The strip over a Reeb chord with its finite puncture away from the origin.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.KnotContact.HalfPlane.ExpNegBound
import Canon.Lemmas.KnotContact.HalfPlane.StripBound
import Canon.Lemmas.KnotContact.StripMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Moving the puncture of a strip

The strip over a chord, composed with a translation of the half plane by a real number `b`, still
converges to the cylinder over the chord at infinity: there it differs from it by a smooth function
of `exp (-w)` that vanishes at zero.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Set Metric
open Complex (I)

variable {K : SpaceKnot}

/-- Far to the right the logarithm of `exp w - b` is `w` plus that of `1 - b exp (-w)`. -/
theorem halfLog_exp_sub {b : ℝ} {w : ℂ} (hw : w ∈ endStrip)
    (hre : 0 < (1 - (b : ℂ) * Complex.exp (-w)).re) :
    halfLog (Complex.exp w - b) = w + Complex.log (1 - b * Complex.exp (-w)) := by
  have h0 : 1 - (b : ℂ) * Complex.exp (-w) ≠ 0 := fun e => by rw [e] at hre; simp at hre
  set L := Complex.log (1 - (b : ℂ) * Complex.exp (-w)) with hL
  have e : Complex.exp (w + L) = Complex.exp w - b := by
    rw [Complex.exp_add, hL, Complex.exp_log h0, Complex.exp_neg]
    field_simp
  have hd : |L.im| < Real.pi / 2 := by
    rw [hL, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  have him : 0 ≤ Real.exp (w + L).re * Real.sin (w + L).im := by
    rw [← Complex.exp_im, e]
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)
  have hsin := nonneg_of_mul_nonneg_right him (Real.exp_pos _)
  have hlo : 0 ≤ (w + L).im := by
    by_contra h
    push Not at h
    exact absurd hsin (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt h
      (by simp only [Complex.add_im]; linarith [hw.1, Real.pi_pos])))
  have hhi : (w + L).im ≤ Real.pi := by
    by_contra h
    push Not at h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := (w + L).im - 2 * Real.pi)
      (by simp only [Complex.add_im]; linarith [hw.2, Real.pi_pos])
      (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  rw [← e, halfLog_exp hlo hhi]

/-- The straight strip is smooth. -/
theorem contDiff_stripLine (c : ReebChord K) : ContDiff ℝ ∞ (stripLine c) :=
  (contDiff_const.add (((Complex.imCLM.contDiff.div_const _).mul contDiff_const).smul
    contDiff_const)).prodMk
    ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).smul contDiff_const)

/-- At infinity the moved strip differs from the cylinder by a function of `exp (-w)`. -/
theorem stripMap_sub_chordCylinder (c : ReebChord K) {b : ℝ} {w : ℂ} (hw : w ∈ endStrip)
    (hre : 0 < (1 - (b : ℂ) * Complex.exp (-w)).re) :
    ((stripMap c 0 (Complex.exp w - b)).1 - (chordCylinder c w).1,
      (Real.exp (c.length / Real.pi * w.re))⁻¹ • (stripMap c 0 (Complex.exp w - b)).2 -
        (1 : ℝ) • c.start.2) =
      stripLine c (Complex.log (1 - b * Complex.exp (-w))) - stripLine c 0 := by
  simp only [stripMap, halfLog_exp_sub hw hre, stripLine, chordCylinder, Complex.ofReal_zero,
    add_zero, Complex.add_im, Complex.add_re, Complex.zero_re, Complex.zero_im, zero_div,
    zero_mul, mul_zero, Real.exp_zero, mul_add, Real.exp_add, smul_smul, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_
  · dsimp only
    match_scalars <;> ring
  · dsimp only
    match_scalars
    field_simp

/-- The strip with its puncture at `b` is asymptotic to its chord at infinity. -/
theorem isAsymptoticTo_stripMap_sub (c : ReebChord K) (b : ℝ) :
    IsAsymptoticTo (fun z => stripMap c 0 (z - b)) 0 1 c := by
  set W : Set ℂ := {v | 0 < (1 - (b : ℂ) * v).re}
  set r : ℝ := 1 / (2 * (|b| + 1))
  have hr : 0 < r := by positivity
  have hW : IsOpen W :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hB : closedBall (0 : ℂ) r ⊆ W := fun v hv => by
    have h1 : ‖(b : ℂ) * v‖ ≤ |b| * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa using hv) (abs_nonneg b)
    have h2 : |b| * r < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [abs_nonneg b]
    have h3 := (Complex.abs_re_le_norm ((b : ℂ) * v)).trans h1
    simp only [W, Set.mem_ofPred_eq, Complex.sub_re, Complex.one_re]
    linarith [le_abs_self ((b : ℂ) * v).re]
  have hG : ContDiffOn ℝ ∞
      (fun v : ℂ => stripLine c (Complex.log (1 - b * v)) - stripLine c 0) W := by
    intro v hv
    have hf : ContDiffAt ℂ ∞ (fun v : ℂ => 1 - (b : ℂ) * v) v := by fun_prop
    have hs : 1 - (b : ℂ) * v ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hv)
    have hl : ContDiffAt ℂ ∞ (fun v : ℂ => Complex.log (1 - (b : ℂ) * v)) v :=
      ContDiffAt.comp (g := Complex.log) v (analyticAt_clog hs).contDiffAt hf
    have hR : ContDiffAt ℝ ∞ (fun v : ℂ => Complex.log (1 - (b : ℂ) * v)) v :=
      hl.restrict_scalars ℝ
    exact ((ContDiffAt.comp v (contDiff_stripLine c).contDiffAt hR).sub
      contDiffAt_const).contDiffWithinAt
  refine ⟨1, one_pos, fun n => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_comp_exp_neg uniqueDiffOn_endStrip hW hr hB hG (by simp) n
  set R : ℝ := max 0 (-Real.log r)
  refine ⟨1, one_pos, C, R + 1, fun w hw hR => ?_⟩
  rw [one_mul] at hR ⊢
  rw [neg_one_mul]
  have hw' : R < w.re := by linarith
  have hmem : ∀ v : ℂ, R < v.re → Complex.exp (-v) ∈ W := fun v hv => hB (by
    have h : -v.re ≤ Real.log r := by
      have := le_max_right (0 : ℝ) (-Real.log r)
      linarith
    simpa [Complex.norm_exp, Real.exp_log hr] using Real.exp_le_exp.2 h)
  refine le_of_eq_of_le ?_ (hC w hw hw')
  congr 1
  refine Filter.EventuallyEq.iteratedFDerivWithin_eq ?_ ?_ n
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw'),
      self_mem_nhdsWithin] with v hv hvs
    simpa only [Complex.ofReal_zero, zero_add] using
      stripMap_sub_chordCylinder c hvs (hmem v hv)
  · simpa only [Complex.ofReal_zero, zero_add] using
      stripMap_sub_chordCylinder c hw (hmem w hw')

end KnotContact

end
