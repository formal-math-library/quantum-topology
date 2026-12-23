/-
The map of the half plane onto the strip over a Reeb chord, for tests and refutations of
punctured discs.
-/
import Canon.KnotContact.CylindricalStructure
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Module

/-!
# The strip over a chord

`halfLog` is the logarithm of the closed upper half plane without the origin; composed with the
straight strip over a chord, translated by `T`, it gives `stripMap`, which satisfies the
Cauchy-Riemann equation of every cylindrical structure.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Complex (I)

/-- The logarithm on the closed upper half plane with imaginary part in `[0, π]`. -/
def halfLog (z : ℂ) : ℂ :=
  Complex.log (-I * z) + (Real.pi / 2 : ℝ) * I

theorem mem_slitPlane {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) : -I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (-I * z).re = z.im := by simp
  have him : (-I * z).im = -z.re := by simp
  rw [hre, him]
  rcases h.eq_or_lt with e | e
  · right
    intro e'
    exact h0 (Complex.ext (by simpa using e') (by simpa using e.symm))
  · exact Or.inl e

theorem hasDerivAt_halfLog {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    HasDerivAt halfLog z⁻¹ z := by
  have := ((Complex.hasDerivAt_log (mem_slitPlane h h0)).comp z
    ((hasDerivAt_id z).const_mul (-I))).add_const ((Real.pi / 2 : ℝ) * I)
  refine this.congr_deriv ?_
  field_simp

/-- On the strip it inverts the exponential. -/
theorem halfLog_exp {w : ℂ} (h0 : 0 ≤ w.im) (hπ : w.im ≤ Real.pi) :
    halfLog (Complex.exp w) = w := by
  have e : -I * Complex.exp w = Complex.exp (w + (-(Real.pi / 2) : ℝ) * I) := by
    rw [Complex.exp_add]
    have : Complex.exp ((-(Real.pi / 2) : ℝ) * I) = -I := by
      rw [Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [this]
    ring
  rw [halfLog, e, Complex.log_exp]
  · push_cast
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    linarith [Real.pi_pos]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    linarith [Real.pi_pos]

variable {K : SpaceKnot}

/-- The straight strip over a chord. -/
def stripLine (c : ReebChord K) (w : ℂ) : Phase :=
  (c.start.1 + (w.im / Real.pi * c.length) • c.start.2,
    Real.exp (c.length / Real.pi * w.re) • c.start.2)

/-- The half plane mapped to the strip over a chord, translated by `T` along the strip. -/
def stripMap (c : ReebChord K) (T : ℝ) (z : ℂ) : Phase :=
  stripLine c (halfLog z + T)

/-- The covector of a chord is not zero. -/
theorem chord_covector_ne_zero (c : ReebChord K) : c.start.2 ≠ 0 := by
  obtain ⟨s, -, h, -⟩ := c.start_mem
  intro e
  simp [e] at h

theorem stripMap_snd_ne_zero (c : ReebChord K) (T : ℝ) (z : ℂ) : (stripMap c T z).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)

theorem stripMap_exp (c : ReebChord K) (T : ℝ) {w : ℂ} (h0 : 0 ≤ w.im) (hπ : w.im ≤ Real.pi) :
    stripMap c T (Complex.exp w) = (c.start.1 + (w.im / Real.pi * c.length) • c.start.2,
      (Real.exp (c.length / Real.pi * T) * Real.exp (c.length / Real.pi * w.re)) • c.start.2) := by
  rw [stripMap, stripLine, halfLog_exp h0 hπ, ← Real.exp_add]
  simp [mul_add, add_comm]

/-- On a positive real the map is at the start of the chord. -/
theorem stripMap_fst_pos (c : ReebChord K) (T : ℝ) {s : ℝ} (hs : 0 < s) :
    (stripMap c T s).1 = c.start.1 := by
  have e : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hs]
  rw [e, stripMap_exp c T (by simp) (by simp [Real.pi_pos.le])]
  simp

/-- On a negative real it is at the end of the chord. -/
theorem stripMap_fst_neg (c : ReebChord K) (T : ℝ) {s : ℝ} (hs : s < 0) :
    (stripMap c T s).1 = c.finish.1 := by
  have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    simp
  rw [e, stripMap_exp c T (by simp [Real.pi_pos.le]) (by simp)]
  simp [ReebChord.finish, reebFlow, Real.pi_ne_zero]

/-- On the real line without the origin the map is on the cone over the lift. -/
theorem stripMap_mem_cone (c : ReebChord K) (T : ℝ) {s : ℝ} (hs : s ≠ 0) :
    stripMap c T s ∈ conormalCone K := by
  refine ⟨stripMap_snd_ne_zero c T s, ?_⟩
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨t, ht, -, hp⟩ := c.finish_mem
    refine ⟨t, by rw [ht, stripMap_fst_neg c T h]; rfl, ?_⟩
    simp only [stripMap, stripLine, real_inner_smul_left]
    exact mul_eq_zero_of_right _ hp
  · obtain ⟨t, ht, -, hp⟩ := c.start_mem
    refine ⟨t, by rw [ht, stripMap_fst_pos c T h], ?_⟩
    simp only [stripMap, stripLine, real_inner_smul_left, hp, mul_zero]

theorem contDiffAt_stripMap (c : ReebChord K) (T : ℝ) {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    ContDiffAt ℝ ∞ (stripMap c T) z := by
  have hl : ContDiffAt ℝ ∞ (fun w => halfLog w + T) z :=
    ((((analyticAt_clog (mem_slitPlane h h0)).contDiffAt.comp z
      (contDiffAt_const.mul contDiffAt_id)).add contDiffAt_const).add
        (contDiffAt_const (c := (T : ℂ)))).restrict_scalars ℝ
  have hc : ContDiff ℝ ∞ (stripLine c) :=
    (contDiff_const.add (((Complex.imCLM.contDiff.div_const _).mul contDiff_const).smul
      contDiff_const)).prodMk
      ((Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)).smul contDiff_const)
  exact (hc.contDiffAt).comp z hl

/-- The derivative of the straight strip. -/
def stripLineDeriv (c : ReebChord K) (w : ℂ) : ℂ →L[ℝ] Phase :=
  ((c.length / Real.pi) • Complex.imCLM).smulRight ((c.start.2, 0) : Phase) +
    ((Real.exp (c.length / Real.pi * w.re) * (c.length / Real.pi)) •
      Complex.reCLM).smulRight ((0, c.start.2) : Phase)

theorem hasFDerivAt_stripLine (c : ReebChord K) (w : ℂ) :
    HasFDerivAt (stripLine c) (stripLineDeriv c w) w := by
  have h1 : HasFDerivAt (fun v : ℂ => v.im / Real.pi * c.length)
      ((c.length / Real.pi) • Complex.imCLM) w := by
    have h := (Complex.imCLM.hasFDerivAt (x := w)).const_smul (c.length / Real.pi)
    rw [show (fun v : ℂ => v.im / Real.pi * c.length) =
      fun v => (c.length / Real.pi) • Complex.imCLM v from funext fun v => by simp; ring]
    exact h
  have h2 : HasFDerivAt (fun v : ℂ => Real.exp (c.length / Real.pi * v.re))
      ((Real.exp (c.length / Real.pi * w.re) * (c.length / Real.pi)) • Complex.reCLM) w := by
    have h := ((Complex.reCLM.hasFDerivAt (x := w)).const_mul (c.length / Real.pi)).exp
    rw [smul_smul] at h
    exact h
  refine (((h1.smul_const c.start.2).const_add c.start.1).prodMk
    (h2.smul_const c.start.2)).congr_fderiv ?_
  ext v <;> simp [stripLineDeriv]

variable {J : Phase → Phase →L[ℝ] Phase}

/-- `J` on the line of a covector and on its Reeb direction, at a positive multiple. -/
theorem apply_line (hJ : IsCylindrical J) (c : ReebChord K) (q : Space) {e : ℝ} (he : 0 < e)
    (a b : ℝ) :
    J (q, e • c.start.2) (a • c.start.2, b • c.start.2) =
      ((b / e) • c.start.2, (-(a * e)) • c.start.2) := by
  have hne : (q, e • c.start.2).2 ≠ 0 := smul_ne_zero he.ne' (chord_covector_ne_zero c)
  obtain ⟨s, -, hn, -⟩ := c.start_mem
  have h1 := hJ.apply_radial (q, e • c.start.2) hne
  simp only [norm_smul, Real.norm_of_nonneg he.le, hn, mul_one, smul_smul,
    inv_mul_cancel₀ he.ne', one_smul] at h1
  have h2 : J (q, e • c.start.2) (c.start.2, 0) = (0, -(e • c.start.2)) := by
    rw [← h1, hJ.apply_apply _ hne]
    simp
  have e1 : ((a • c.start.2, b • c.start.2) : Phase) =
      a • (c.start.2, 0) + (b / e) • (0, e • c.start.2) := by
    simp [smul_smul, div_mul_cancel₀ _ he.ne']
  rw [e1, map_add, map_smul, map_smul, h1, h2]
  simp [smul_smul]

theorem uniqueDiffWithinAt_upper {z : ℂ} (h : 0 ≤ z.im) :
    UniqueDiffWithinAt ℝ {w : ℂ | 0 ≤ w.im} z := by
  refine uniqueDiffWithinAt_convex (convex_halfSpace_im_ge 0) ?_ (subset_closure h)
  exact ⟨I, interior_mono (s := {w : ℂ | 0 < w.im})
    (fun w (hw : 0 < w.im) => hw.le)
    (by rw [(isOpen_lt continuous_const Complex.continuous_im).interior_eq]; simp)⟩

/-- The map solves the Cauchy-Riemann equation of a cylindrical structure on the half plane. -/
theorem fderiv_stripMap (hJ : IsCylindrical J) (c : ReebChord K) (T : ℝ) {z : ℂ} (h : 0 ≤ z.im)
    (h0 : z ≠ 0) :
    fderiv ℝ (stripMap c T) z 1 + J (stripMap c T z) (fderiv ℝ (stripMap c T) z I) = 0 := by
  have hd : HasFDerivAt (stripMap c T) ((stripLineDeriv c (halfLog z + T)).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_stripLine c _).comp z
      (((hasDerivAt_halfLog h h0).add_const (T : ℂ)).hasFDerivAt.restrictScalars ℝ)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    one_mul, stripLineDeriv, add_apply, smul_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, zero_add, zero_sub, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
    add_zero]
  rw [stripMap, stripLine, apply_line hJ c _ (Real.exp_pos _)]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  · match_scalars
    field_simp
    ring
  · match_scalars
    ring

/-- The same equation with derivatives within the half plane. -/
theorem fderivWithin_stripMap (hJ : IsCylindrical J) (c : ReebChord K) (T : ℝ) {z : ℂ}
    (h : 0 ≤ z.im) (h0 : z ≠ 0) :
    fderivWithin ℝ (stripMap c T) {w : ℂ | 0 ≤ w.im} z 1 +
      J (stripMap c T z) (fderivWithin ℝ (stripMap c T) {w : ℂ | 0 ≤ w.im} z I) = 0 := by
  rw [fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper h)
    ((contDiffAt_stripMap c T h h0).differentiableAt (by simp))]
  exact fderiv_stripMap hJ c T h h0

end KnotContact

end
