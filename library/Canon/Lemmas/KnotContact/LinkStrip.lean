/-
The strip over a segment of the Reeb flow, for tests and refutations of discs on the link of a
conormal torus and a fibre sphere.
-/
import Canon.Lemmas.KnotContact.StripMap

/-!
# The strip over a segment

For a unit covector `x` and a length `L`, `flowStrip x L a b` maps the closed half plane without
the point `b` onto the strip over the segment of the flow from `x` of length `L`: the point `b` is
sent to the lower end, and `a` scales the covector.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Complex (I)

/-- The straight strip over a segment of the flow, with the covectors scaled by `a`. -/
def flowLine (x : Phase) (L a : ℝ) (w : ℂ) : Phase :=
  (x.1 + (w.im / Real.pi * L) • x.2, (a * Real.exp (L / Real.pi * w.re)) • x.2)

/-- The half plane mapped to the strip over the segment, the puncture at `b`. -/
def flowStrip (x : Phase) (L a b : ℝ) (z : ℂ) : Phase :=
  flowLine x L a (halfLog (z - b))

variable {x : Phase} {L a b : ℝ}

theorem unit_ne_zero (hx : ‖x.2‖ = 1) : x.2 ≠ 0 := fun e => by simp [e] at hx

theorem flowStrip_snd_ne_zero (hx : ‖x.2‖ = 1) (ha : a ≠ 0) (z : ℂ) :
    (flowStrip x L a b z).2 ≠ 0 :=
  smul_ne_zero (mul_ne_zero ha (Real.exp_pos _).ne') (unit_ne_zero hx)

theorem flowStrip_exp {w : ℂ} (h0 : 0 ≤ w.im) (hπ : w.im ≤ Real.pi) :
    flowStrip x L a b (b + Complex.exp w) =
      (x.1 + (w.im / Real.pi * L) • x.2, (a * Real.exp (L / Real.pi * w.re)) • x.2) := by
  rw [flowStrip, add_sub_cancel_left, halfLog_exp h0 hπ, flowLine]

/-- To the right of the puncture the point is the beginning of the segment. -/
theorem flowStrip_fst_right {s : ℝ} (hs : b < s) : (flowStrip x L a b s).1 = x.1 := by
  have e : (s : ℂ) = b + Complex.exp (Real.log (s - b) : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (sub_pos.2 hs)]
    simp
  rw [e, flowStrip_exp (by simp) (by simp [Real.pi_pos.le])]
  simp

/-- To the left of the puncture it is the other end of the segment. -/
theorem flowStrip_fst_left {s : ℝ} (hs : s < b) :
    (flowStrip x L a b s).1 = (reebFlow L x).1 := by
  have e : (s : ℂ) = b + Complex.exp ((Real.log (b - s) : ℝ) + Real.pi * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (sub_pos.2 hs)]
    simp
  rw [e, flowStrip_exp (by simp [Real.pi_pos.le]) (by simp)]
  simp [reebFlow, Real.pi_ne_zero]

theorem contDiffAt_flowStrip {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ b) :
    ContDiffAt ℝ ∞ (flowStrip x L a b) z := by
  have hm : 0 ≤ (z - b).im := by simpa using h
  have hl : ContDiffAt ℝ ∞ (fun w : ℂ => halfLog (w - b)) z :=
    (((analyticAt_clog (mem_slitPlane hm (sub_ne_zero.2 h0))).contDiffAt.comp z
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).add
        contDiffAt_const).restrict_scalars ℝ
  have hc : ContDiff ℝ ∞ (flowLine x L a) :=
    (contDiff_const.add (((Complex.imCLM.contDiff.div_const _).mul contDiff_const).smul
      contDiff_const)).prodMk
      ((contDiff_const.mul
        (Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff))).smul contDiff_const)
  exact (hc.contDiffAt).comp z hl

/-- The derivative of the straight strip. -/
def flowLineDeriv (x : Phase) (L a : ℝ) (w : ℂ) : ℂ →L[ℝ] Phase :=
  ((L / Real.pi) • Complex.imCLM).smulRight ((x.2, 0) : Phase) +
    ((a * Real.exp (L / Real.pi * w.re) * (L / Real.pi)) •
      Complex.reCLM).smulRight ((0, x.2) : Phase)

theorem hasFDerivAt_flowLine (w : ℂ) :
    HasFDerivAt (flowLine x L a) (flowLineDeriv x L a w) w := by
  have h1 : HasFDerivAt (fun v : ℂ => v.im / Real.pi * L) ((L / Real.pi) • Complex.imCLM) w := by
    have h := (Complex.imCLM.hasFDerivAt (x := w)).const_smul (L / Real.pi)
    rw [show (fun v : ℂ => v.im / Real.pi * L) =
      fun v => (L / Real.pi) • Complex.imCLM v from funext fun v => by simp; ring]
    exact h
  have h2 : HasFDerivAt (fun v : ℂ => a * Real.exp (L / Real.pi * v.re))
      ((a * Real.exp (L / Real.pi * w.re) * (L / Real.pi)) • Complex.reCLM) w := by
    have h := (((Complex.reCLM.hasFDerivAt (x := w)).const_mul (L / Real.pi)).exp).const_mul a
    rw [smul_smul, smul_smul] at h
    exact h
  refine (((h1.smul_const x.2).const_add x.1).prodMk (h2.smul_const x.2)).congr_fderiv ?_
  ext v <;> simp [flowLineDeriv]

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The map solves the Cauchy-Riemann equation of every cylindrical structure. -/
theorem fderivWithin_flowStrip (hJ : IsCylindrical J) (hx : ‖x.2‖ = 1) (ha : 0 < a) {z : ℂ}
    (h : 0 ≤ z.im) (h0 : z ≠ b) :
    fderivWithin ℝ (flowStrip x L a b) {w : ℂ | 0 ≤ w.im} z 1 +
      J (flowStrip x L a b z) (fderivWithin ℝ (flowStrip x L a b) {w : ℂ | 0 ≤ w.im} z I) = 0 := by
  have hm : 0 ≤ (z - b).im := by simpa using h
  rw [fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper h)
    ((contDiffAt_flowStrip h h0).differentiableAt (by simp))]
  have hd : HasFDerivAt (flowStrip x L a b) ((flowLineDeriv x L a (halfLog (z - b))).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z - b)⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_flowLine _).comp z
      (((hasDerivAt_halfLog hm (sub_ne_zero.2 h0)).comp_sub_const z
        (b : ℂ)).hasFDerivAt.restrictScalars ℝ)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    one_mul, flowLineDeriv, add_apply, smul_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, zero_add, zero_sub, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
    add_zero]
  rw [flowStrip, flowLine]
  set e := a * Real.exp (L / Real.pi * (halfLog (z - b)).re) with he
  have hpos : 0 < e := by positivity
  have hne : ((x.1 + ((halfLog (z - b)).im / Real.pi * L) • x.2, e • x.2) : Phase).2 ≠ 0 :=
    smul_ne_zero hpos.ne' (unit_ne_zero hx)
  have h1 := hJ.apply_radial _ hne
  simp only [norm_smul, Real.norm_of_nonneg hpos.le, hx, mul_one, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul] at h1
  have h2 : J (x.1 + ((halfLog (z - b)).im / Real.pi * L) • x.2, e • x.2) (x.2, 0) =
      (0, -(e • x.2)) := by
    rw [← h1, hJ.apply_apply _ hne]
    simp
  have line : ∀ u v : ℝ, J (x.1 + ((halfLog (z - b)).im / Real.pi * L) • x.2, e • x.2)
      (u • x.2, v • x.2) = ((v / e) • x.2, (-(u * e)) • x.2) := fun u v => by
    rw [show ((u • x.2, v • x.2) : Phase) = u • (x.2, 0) + (v / e) • (0, e • x.2) by
      simp [smul_smul, div_mul_cancel₀ _ hpos.ne'], map_add, map_smul, map_smul, h1, h2]
    simp [smul_smul]
  rw [line]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  · match_scalars
    field_simp
    ring
  · match_scalars
    ring

end KnotContact

end
