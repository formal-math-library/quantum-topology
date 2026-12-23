/-
The strip over a chord of the link with its puncture off the origin.
-/
import Canon.Lemmas.KnotContact.LinkStripDisc
import Canon.Lemmas.KnotContact.StripShift

/-!
# A strip with its puncture elsewhere

At infinity the map `z ↦ T (z - b)`, with `T` the strip over a chord, differs from the cylinder by
a smooth function of `exp (-w)` that vanishes at the origin, so it converges exponentially.

## Main definitions

* `KnotContact.LinkDiscSanity.shiftedStrip`: the disc.
-/

noncomputable section

namespace KnotContact.LinkDiscSanity

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The strip with its puncture at `b` converges at infinity. -/
theorem asymptotic_top_shift (c : LinkChord K p) (b : ℝ) :
    IsAsymptoticToCylinder (fun z => flowStrip c.start c.length 1 0 (z - b)) 0 1
      (c.cylinder false) := by
  set W : Set ℂ := {v | 0 < (1 - (b : ℂ) * v).re}
  set r : ℝ := 1 / (2 * (|b| + 1))
  have hr : 0 < r := by positivity
  have hW : IsOpen W :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hB : Metric.closedBall (0 : ℂ) r ⊆ W := fun v hv => by
    have h := (le_abs_self _).trans (Complex.abs_re_le_norm ((b : ℂ) * v))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    have h2 : |b| * ‖v‖ ≤ |b| * r :=
      mul_le_mul_of_nonneg_left (by simpa using hv) (abs_nonneg b)
    have h3 : |b| * r < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [abs_nonneg b]
    show 0 < (1 - (b : ℂ) * v).re
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  set line := flowLine c.start c.length 1
  have hline : ContDiff ℝ ∞ line :=
    (contDiff_const.add (((Complex.imCLM.contDiff.div_const _).mul contDiff_const).smul
      contDiff_const)).prodMk
      ((contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff))).smul contDiff_const)
  have hG : ContDiffOn ℝ ∞ (fun v : ℂ => line (Complex.log (1 - b * v)) - line 0) W := by
    intro v hv
    have hf : ContDiffAt ℂ ∞ (fun v : ℂ => 1 - (b : ℂ) * v) v := by fun_prop
    have hl : ContDiffAt ℂ ∞ (fun v : ℂ => Complex.log (1 - (b : ℂ) * v)) v :=
      ContDiffAt.comp (g := Complex.log) v
        (analyticAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl hv))).contDiffAt hf
    exact ((hline.contDiffAt.comp v (hl.restrict_scalars ℝ)).sub
      contDiffAt_const).contDiffWithinAt
  refine ⟨1, one_pos, fun n => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_comp_exp_neg uniqueDiffOn_endStrip hW hr hB hG (by simp) n
  set R : ℝ := max 0 (-Real.log r)
  refine ⟨1, one_pos, C, R + 1, fun w hw hwr => ?_⟩
  rw [one_mul] at hwr ⊢
  rw [neg_one_mul]
  refine le_of_eq_of_le (congrArg _ ?_) (hC w hw (by linarith))
  have key : ∀ v ∈ endStrip, R < v.re →
      ((flowStrip c.start c.length 1 0 ((0 : ℝ) + Complex.exp v - b)).1 -
          (c.cylinder false v).1, ‖(c.cylinder false v).2‖⁻¹ •
          ((flowStrip c.start c.length 1 0 ((0 : ℝ) + Complex.exp v - b)).2 -
            (1 : ℝ) • (c.cylinder false v).2)) =
        line (Complex.log (1 - b * Complex.exp (-v))) - line 0 := fun v hvs hv => by
    have hmem : Complex.exp (-v) ∈ W := hB <| by
      have h : -v.re ≤ Real.log r := by
        linarith [le_max_right (0 : ℝ) (-Real.log r)]
      simpa [Complex.norm_exp, Real.exp_log hr] using Real.exp_le_exp.2 h
    simp only [Complex.ofReal_zero, zero_add, flowStrip, sub_zero, halfLog_exp_sub hvs hmem,
      line, flowLine, LinkChord.cylinder, flowCylinder, cond_false, norm_smul, norm_start,
      mul_one, one_mul, Real.norm_eq_abs, Real.abs_exp, Complex.add_im, Complex.add_re]
    refine Prod.ext ?_ ?_
    · simp
      module
    · simp [mul_add, Real.exp_add, smul_sub, smul_smul]
  refine Filter.EventuallyEq.iteratedFDerivWithin_eq ?_ (key w hw (by linarith)) n
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show R < w.re by linarith)),
    self_mem_nhdsWithin] with v hv hvs
  exact key v hvs hv

/-- The strip over a chord, its puncture at `b`. -/
def shiftedStrip (hJ : IsCylindrical J) (c : LinkChord K p) (b : ℝ) : LinkDisc K p J where
  arity := 1
  puncture _ := b
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  isPositive _ := false
  toFun z := flowStrip c.start c.length 1 0 (z - b)
  top := c
  chord _ := c
  shape := .inl fun _ => rfl
  contDiffOn z hz := ((contDiffAt_flowStrip (by simpa using hz.1)
    (by simpa [sub_eq_zero] using hz.2 0)).comp z
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  fibre_ne_zero z _ := flowStrip_snd_ne_zero (norm_start c) one_ne_zero _
  holomorphic z hz := by
    have e : (fun w : ℂ => flowStrip c.start c.length 1 0 (w - b)) =
        flowStrip c.start c.length 1 b := by
      funext w
      simp [flowStrip]
    rw [e, show flowStrip c.start c.length 1 0 (z - b) = flowStrip c.start c.length 1 b z from
      congrFun e z]
    exact fderivWithin_flowStrip hJ (norm_start c) one_pos hz.1 (by simpa using hz.2 0)
  boundary s hs := by
    have := (trivialStrip hJ c one_pos).boundary (s - b) fun i => sub_ne_zero.2 (hs 0)
    simpa [trivialStrip] using this
  asymptotic_top := asymptotic_top_shift c b
  cylindrical := hJ
  asymptotic i := ⟨1, one_pos, fun n => ⟨1, one_pos, 0, 0, fun w hw _ => by
    rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
      (fun v hv => by
        simp [flowStrip_exp_zero hv.1 hv.2, LinkChord.cylinder, flowCylinder]) hw n]
    simp⟩⟩

end KnotContact.LinkDiscSanity

end
