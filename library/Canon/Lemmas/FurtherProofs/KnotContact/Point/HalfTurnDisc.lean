/-
The half turn over the segment from a point to its foot on a knot is a disc for the standard
structure.
-/
import Canon.Lemmas.KnotContact.LinkStripDisc
import Canon.Lemmas.KnotContact.MixedLine
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The half turns are discs

In strip coordinates `w` the half turn over the chord `c` of length `δ` with direction `e` is
`(p + (δ im w / π) e, ‖b‖ sinh (δ re w / π) e + b)`.  Its covector has the length
`‖b‖ cosh (δ re w / π)`, which makes it holomorphic for the standard structure.

## Main results

* `KnotContact.exists_hasTwoTops`: the half turn is a disc with two positive ends.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter
open StructureModels (standard)

variable {K : SpaceKnot} {p : Space}

/-- The half turn in strip coordinates. -/
def halfTurnLine (c : LinkChord K p) (b : Space) (w : ℂ) : Phase :=
  (c.start.1 + (c.length / Real.pi * w.im) • c.start.2,
    (‖b‖ * Real.sinh (c.length / Real.pi * w.re)) • c.start.2 + b)

/-- On the half plane the half turn is its strip form at the logarithm. -/
theorem halfTurn_eq (c : LinkChord K p) (b : Space) {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    c.halfTurn b z = halfTurnLine c b (halfLog z) := by
  have e : Complex.exp (Complex.log z) = z := Complex.exp_log h0
  have hl : halfLog z = Complex.log z := by
    conv_lhs => rw [← e]
    exact halfLog_exp (by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 h)
      (by rw [Complex.log_im]; exact Complex.arg_le_pi z)
  rw [hl, halfTurnLine, Complex.log_re, Complex.log_im, LinkChord.halfTurn]

theorem halfTurn_exp (c : LinkChord K p) (b : Space) {w : ℂ} (h : w ∈ endStrip) :
    c.halfTurn b (Complex.exp w) = halfTurnLine c b w := by
  have hw : 0 ≤ (Complex.exp w).im := by
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  rw [halfTurn_eq c b hw (Complex.exp_ne_zero w), halfLog_exp h.1 h.2]

/-- The length of its covectors. -/
theorem norm_halfTurnLine {c : LinkChord K p} {b : Space} (hbc : ⟪b, c.start.2⟫ = 0) (w : ℂ) :
    ‖(halfTurnLine c b w).2‖ = ‖b‖ * Real.cosh (c.length / Real.pi * w.re) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.cosh_pos _).le), halfTurnLine,
    norm_add_sq_real, real_inner_smul_left, real_inner_comm, hbc, norm_smul,
    LinkDiscSanity.norm_start c, Real.norm_eq_abs, mul_one, sq_abs, mul_pow, mul_pow, Real.cosh_sq]
  ring

/-- The derivative of the half turn in strip coordinates. -/
def halfTurnLineDeriv (c : LinkChord K p) (b : Space) (w : ℂ) : ℂ →L[ℝ] Phase :=
  ((c.length / Real.pi) • Complex.imCLM).smulRight ((c.start.2, 0) : Phase) +
    ((‖b‖ * (Real.cosh (c.length / Real.pi * w.re) * (c.length / Real.pi))) •
      Complex.reCLM).smulRight ((0, c.start.2) : Phase)

theorem hasFDerivAt_halfTurnLine (c : LinkChord K p) (b : Space) (w : ℂ) :
    HasFDerivAt (halfTurnLine c b) (halfTurnLineDeriv c b w) w := by
  have h1 : HasFDerivAt (fun v : ℂ => c.length / Real.pi * v.im)
      ((c.length / Real.pi) • Complex.imCLM) w :=
    (Complex.imCLM.hasFDerivAt (x := w)).const_smul (c.length / Real.pi)
  have h2 : HasFDerivAt (fun v : ℂ => ‖b‖ * Real.sinh (c.length / Real.pi * v.re))
      ((‖b‖ * (Real.cosh (c.length / Real.pi * w.re) * (c.length / Real.pi))) •
        Complex.reCLM) w := by
    have h3 : HasDerivAt (fun x : ℝ => ‖b‖ * Real.sinh (c.length / Real.pi * x))
        (‖b‖ * (Real.cosh (c.length / Real.pi * w.re) * (c.length / Real.pi))) w.re := by
      simpa using (((hasDerivAt_id w.re).const_mul (c.length / Real.pi)).sinh).const_mul ‖b‖
    exact h3.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  refine (((h1.smul_const c.start.2).const_add c.start.1).prodMk
    ((h2.smul_const c.start.2).add_const b)).congr_fderiv ?_
  ext v <;> simp [halfTurnLineDeriv]

theorem contDiff_halfTurnLine (c : LinkChord K p) (b : Space) : ContDiff ℝ ∞ (halfTurnLine c b) :=
  (contDiff_const.add ((contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const)).prodMk
    (((contDiff_const.mul (contDiff_const.mul Complex.reCLM.contDiff).sinh).smul
      contDiff_const).add contDiff_const)

theorem contDiffWithinAt_halfTurn (c : LinkChord K p) (b : Space) {S : Set ℂ}
    (hS : S ⊆ upperHalf \ {0}) {z : ℂ} (hz : z ∈ S) : ContDiffWithinAt ℝ ∞ (c.halfTurn b) S z := by
  have h : ContDiffAt ℝ ∞ (fun v => halfTurnLine c b (halfLog v)) z :=
    (contDiff_halfTurnLine c b).contDiffAt.comp z
      ((((analyticAt_clog (mem_slitPlane (hS hz).1 (hS hz).2)).contDiffAt.comp z
        (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).restrict_scalars ℝ)
  exact h.contDiffWithinAt.congr (fun v hv => halfTurn_eq c b (hS hv).1 (hS hv).2)
    (halfTurn_eq c b (hS hz).1 (hS hz).2)

/-- The half turn is holomorphic for the standard structure. -/
theorem fderivWithin_halfTurn {c : LinkChord K p} {b : Space} (hb : b ≠ 0)
    (hbc : ⟪b, c.start.2⟫ = 0) {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    fderivWithin ℝ (c.halfTurn b) upperHalf z 1 +
      standard (c.halfTurn b z) (fderivWithin ℝ (c.halfTurn b) upperHalf z I) = 0 := by
  have hd : HasFDerivAt (fun v => halfTurnLine c b (halfLog v))
      ((halfTurnLineDeriv c b (halfLog z)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_halfTurnLine c b _).comp z
      ((hasDerivAt_halfLog h h0).hasFDerivAt.restrictScalars ℝ)
  have he : c.halfTurn b =ᶠ[𝓝[upperHalf] z] fun v => halfTurnLine c b (halfLog v) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)]
      with v hv hv0 using halfTurn_eq c b hv hv0
  rw [he.fderivWithin_eq (halfTurn_eq c b h h0), show upperHalf = {w : ℂ | 0 ≤ w.im} from rfl,
    fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper h) hd.differentiableAt, hd.fderiv,
    halfTurn_eq c b h h0, StructureModels.standard_apply, norm_halfTurnLine hbc]
  have hn := norm_pos_iff.2 hb
  have hc := Real.cosh_pos (c.length / Real.pi * (halfLog z).re)
  refine Prod.ext ?_ ?_
  · simp [halfTurnLineDeriv, smul_smul]
    rw [← neg_smul, ← add_smul]
    refine (congrArg (· • _) ?_).trans (zero_smul ℝ _)
    field_simp
    ring
  · simp [halfTurnLineDeriv, smul_smul]
    rw [← neg_smul, ← add_smul]
    refine (congrArg (· • _) ?_).trans (zero_smul ℝ _)
    ring

/-- The half turn is a disc with two positive ends for the standard structure. -/
theorem exists_hasTwoTops {c c' : LinkChord K p} {s : ℝ} (hc : c.IsToKnot) (hs : c.finish.1 = K 0 s)
    (hc' : c'.IsFromKnot) (hs' : c'.start.1 = K 0 s) {b : Space} (hb : b ≠ 0)
    (hbc : ⟪b, c.start.2⟫ = 0) (hbK : ⟪b, deriv (K 0) s⟫ = 0) :
    ∃ D : LinkDisc K p standard, D.HasTwoTops c c' ∧ (∀ i, D.puncture i = 0) ∧
      D.toFun = c.halfTurn b := by
  have hπ := Real.pi_pos
  have hp : c.start.1 = p := hc.1.1
  have he := LinkDiscSanity.norm_start c
  have he' := LinkDiscSanity.norm_start c'
  have hf : K 0 s = p + c.length • c.start.2 := hs.symm.trans (congrArg (· + _) hp)
  have hf' : K 0 s + c'.length • c'.start.2 = p := by rw [← hs']; exact hc'.2.1
  have hv : c'.length • c'.start.2 = -(c.length • c.start.2) := by
    rw [hf, add_assoc, add_eq_left] at hf'
    exact eq_neg_of_add_eq_zero_right hf'
  have hl : c'.length = c.length := by
    have := congrArg norm hv
    rwa [norm_neg, norm_smul, norm_smul, he, he', mul_one, mul_one, Real.norm_of_nonneg
      c'.length_pos.le, Real.norm_of_nonneg c.length_pos.le] at this
  have hd : c'.start.2 = -c.start.2 := by
    rw [hl, ← smul_neg] at hv
    exact smul_right_injective _ c.length_pos.ne' hv
  have hcK : ⟪c.start.2, deriv (K 0) s⟫ = 0 := by
    obtain ⟨t, ht, -, h⟩ := hc.2
    rw [hs] at ht
    rwa [← (deriv_parameter K t).1, ht, (deriv_parameter K s).1] at h
  have hne : ∀ w, (halfTurnLine c b w).2 ≠ 0 := fun w => norm_ne_zero_iff.1 (by
    rw [norm_halfTurnLine hbc]
    exact mul_ne_zero (norm_ne_zero_iff.2 hb) (Real.cosh_pos _).ne')
  have hn : ∀ t : ℝ, ‖Real.exp t • c.start.2‖⁻¹ = Real.exp (-t) := fun t => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg]
  refine ⟨{
    arity := 1
    puncture := fun _ => 0
    puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
    isPositive := fun _ => true
    toFun := c.halfTurn b
    top := c
    chord := fun _ => c'
    shape := .inr ⟨hc, 0, rfl, rfl, hc', fun j hj => absurd (Subsingleton.elim j 0) hj⟩
    contDiffOn := fun z hz => contDiffWithinAt_halfTurn c b
      (fun v hv => ⟨hv.1, by simpa using hv.2 0⟩) hz
    fibre_ne_zero := fun z hz => by
      rw [halfTurn_eq c b hz.1 (by simpa using hz.2 0)]
      exact hne _
    holomorphic := fun z hz => fderivWithin_halfTurn hb hbc hz.1 (by simpa using hz.2 0)
    boundary := fun x hx => ?_
    asymptotic_top := ?_
    asymptotic := fun _ => ?_
    cylindrical := StructureModels.isCylindrical_standard }, ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    fun _ => rfl, rfl⟩
  · have hx0 : x ≠ 0 := hx 0
    rcases lt_or_gt_of_ne hx0 with h | h
    · have e : (x : ℂ) = Complex.exp ((Real.log (-x) : ℝ) + Real.pi * I) := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
        simp
      rw [e, halfTurn_exp c b ⟨by simp [hπ.le], by simp⟩]
      refine Or.inl ⟨hne _, s, ?_, ?_⟩
      · simp [halfTurnLine, hf, hp, hπ.ne']
      · simp [halfTurnLine, inner_add_left, real_inner_smul_left, hcK, hbK]
    · have e : (x : ℂ) = Complex.exp (Real.log x : ℝ) := by
        rw [← Complex.ofReal_exp, Real.exp_log h]
      rw [e, halfTurn_exp c b ⟨by simp, by simp [hπ.le]⟩]
      exact Or.inr ⟨by simp [halfTurnLine, hp], hne _⟩
  · refine ⟨‖b‖ / 2, half_pos (norm_pos_iff.2 hb), fun n => ?_⟩
    obtain ⟨δ, hδ, C, R, hC⟩ := isExpDecaying_exp (σ := 1) (k := -(c.length / Real.pi)) (by ring)
      (by have := c.length_pos; rw [one_mul]; exact neg_lt_zero.2 (by positivity))
      ((0, -((‖b‖ / 2) • c.start.2)) : Phase) (0, b) n
    refine ⟨δ, hδ, C, R, fun w hw hr => le_of_eq_of_le ?_ (hC w hw hr)⟩
    refine congrArg _ (iteratedFDerivWithin_congr (fun v hv => ?_) hw n)
    simp only [Complex.ofReal_zero, zero_add, halfTurn_exp c b hv, halfTurnLine,
      LinkChord.cylinder, flowCylinder, cond_false]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      module
    · simp only [Prod.smul_mk, Prod.mk_add_mk]
      rw [hn, show 2 * -(c.length / Real.pi) * v.re = -(c.length / Real.pi * v.re) +
        -(c.length / Real.pi * v.re) by ring, Real.exp_add, Real.sinh_eq, neg_mul]
      module
  · refine ⟨‖b‖ / 2, half_pos (norm_pos_iff.2 hb), fun n => ?_⟩
    obtain ⟨δ, hδ, C, R, hC⟩ := isExpDecaying_exp (σ := -1) (k := c.length / Real.pi) (by ring)
      (by have := c.length_pos; rw [neg_one_mul]; exact neg_lt_zero.2 (by positivity))
      ((0, (‖b‖ / 2) • c.start.2) : Phase) (0, b) n
    refine ⟨δ, hδ, C, R, fun w hw hr => le_of_eq_of_le ?_ (hC w hw hr)⟩
    refine congrArg _ (iteratedFDerivWithin_congr (fun v hv => ?_) hw n)
    simp only [Complex.ofReal_zero, zero_add, halfTurn_exp c b hv, halfTurnLine,
      LinkChord.cylinder, flowCylinder, cond_true, hl, hd, hs', hf, hp]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      rw [show (Real.pi * I - v).im = Real.pi - v.im by simp, sub_div, div_self hπ.ne']
      module
    · simp only [Prod.smul_mk, Prod.mk_add_mk]
      rw [show (Real.pi * I - v).re = -v.re by simp, smul_neg, norm_neg, hn, mul_neg, neg_neg,
        show 2 * (c.length / Real.pi) * v.re = c.length / Real.pi * v.re +
        c.length / Real.pi * v.re by ring, Real.exp_add, Real.sinh_eq]
      module

end KnotContact

end
