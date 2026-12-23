/-
A torus of revolution with a flat spot, and the torus without an open disc.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.Bordism.EulerCharExamples
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A torus with a flat spot

The surface `h ((y₀² + y₁² - 4)²) + y₂² = 1`, with `h` vanishing up to `1` and then increasing
beyond `1`, is a torus of revolution that contains a disc of the plane `y₂ = 1` around
`(2, 0, 1)`.  Without the open disc of radius `1/10` around that point it is connected and of
Euler characteristic `-1`.

## Main results

* `FoamCat.FlatSpotTorus.eulerCharacteristic_punctured`: the Euler characteristic.
* `FoamCat.FlatSpotTorus.isConnected_punctured`: connectedness.
* `FoamCat.FlatSpotTorus.fderiv_torusFun_ne_zero`: the torus is regular.
-/

open scoped ContDiff Topology
open Set Metric

noncomputable section

namespace FoamCat.FlatSpotTorus

/-- The profile `h`. -/
def bump (w : ℝ) : ℝ := 2 * expNegInvGlue (w - 1)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

theorem bump_nonneg (w : ℝ) : 0 ≤ bump w := mul_nonneg two_pos.le (expNegInvGlue.nonneg _)

theorem bump_of_le {w : ℝ} (h : w ≤ 1) : bump w = 0 := by
  simp [bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]

theorem monotone_bump : Monotone bump := fun _ _ h =>
  mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (sub_le_sub h (by norm_num))) two_pos.le

theorem bump_lt_bump {v w : ℝ} (h : v < w) (hw : 0 < bump w) : bump v < bump w := by
  have h1 : 1 < w := by
    by_contra h'
    exact hw.not_ge (bump_of_le (not_lt.1 h')).le
  rcases le_or_gt v 1 with hv | hv
  · rwa [bump_of_le hv]
  simp only [bump, expNegInvGlue, if_neg (not_le.2 (sub_pos.2 h1)),
    if_neg (not_le.2 (sub_pos.2 hv))]
  gcongr

theorem one_lt_bump {w : ℝ} (h : 4 ≤ w) : 1 < bump w := by
  refine lt_of_lt_of_le ?_ (monotone_bump h)
  have := Real.add_one_le_exp (-(3 : ℝ)⁻¹)
  simp only [bump, expNegInvGlue, if_neg (show ¬(4 - 1 : ℝ) ≤ 0 by norm_num)]
  norm_num at this ⊢
  linarith

theorem exists_hasDerivAt_bump {w : ℝ} (h : 1 < w) : ∃ d, 0 < d ∧ HasDerivAt bump d w := by
  have := ((expNegInvGlue_hasDerivAt_of_pos (sub_pos.2 h)).comp w
    ((hasDerivAt_id w).sub_const 1)).const_mul 2
  refine ⟨_, ?_, this⟩
  have := expNegInvGlue.pos_of_pos (sub_pos.2 h)
  positivity

/-- The defining function of the torus. -/
def torusFun (y : ℝ × ℝ × ℝ) : ℝ := bump ((y.1 ^ 2 + y.2.1 ^ 2 - 4) ^ 2) + y.2.2 ^ 2 - 1

theorem contDiff_torusFun : ContDiff ℝ ∞ torusFun := by
  unfold torusFun
  have h : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => bump ((y.1 ^ 2 + y.2.1 ^ 2 - 4) ^ 2) :=
    contDiff_bump.comp (by fun_prop)
  fun_prop

/-- The torus. -/
def torus : Set (ℝ × ℝ × ℝ) := {y | torusFun y = 0}

theorem bump_add_sq {y : ℝ × ℝ × ℝ} (hy : y ∈ torus) :
    bump ((y.1 ^ 2 + y.2.1 ^ 2 - 4) ^ 2) + y.2.2 ^ 2 = 1 := sub_eq_zero.1 hy

/-- A point at which the defining function is not positive lies near the origin. -/
theorem bounds {y : ℝ × ℝ × ℝ} (hy : torusFun y ≤ 0) :
    (y.1 ^ 2 + y.2.1 ^ 2 - 4) ^ 2 < 4 ∧ y.2.2 ^ 2 ≤ 1 := by
  unfold torusFun at hy
  refine ⟨?_, by nlinarith [bump_nonneg ((y.1 ^ 2 + y.2.1 ^ 2 - 4) ^ 2)]⟩
  by_contra h
  nlinarith [one_lt_bump (not_lt.1 h), sq_nonneg y.2.2]

/-- Near `(2, 0, 1)` the defining function is `y₂² - 1`. -/
theorem torusFun_eq_of_near {y : ℝ × ℝ × ℝ}
    (h : (y.1 - 2) ^ 2 + y.2.1 ^ 2 + (y.2.2 - 1) ^ 2 ≤ 1 / 21) :
    torusFun y = y.2.2 ^ 2 - 1 := by
  have h1 : (y.1 - 2) ^ 2 ≤ (11 / 50) ^ 2 := by
    nlinarith [sq_nonneg y.2.1, sq_nonneg (y.2.2 - 1)]
  obtain ⟨l, r⟩ := abs_le.1 (abs_le_of_sq_le_sq h1 (by norm_num))
  rw [torusFun, bump_of_le, zero_add]
  have e : y.1 ^ 2 + y.2.1 ^ 2 - 4 = (y.1 - 2) ^ 2 + y.2.1 ^ 2 + 4 * (y.1 - 2) := by ring
  rw [sq_le_one_iff_abs_le_one, abs_le, e]
  constructor <;> nlinarith [sq_nonneg (y.2.2 - 1), sq_nonneg y.2.1]

/-- The torus is regular. -/
theorem fderiv_torusFun_ne_zero {y : ℝ × ℝ × ℝ} (hy : y ∈ torus) :
    fderiv ℝ torusFun y ≠ 0 := by
  obtain ⟨a, b, c⟩ := y
  intro h0
  have hd : HasFDerivAt torusFun (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (a, b, c) :=
    h0 ▸ (contDiff_torusFun.differentiable (by simp)).differentiableAt.hasFDerivAt
  have he := bump_add_sq hy
  simp only at he
  rcases eq_or_ne c 0 with rfl | hc
  · set R := a ^ 2 + b ^ 2 with hR
    have hb : bump ((R - 4) ^ 2) = 1 := by simpa using he
    have h1 : 1 < (R - 4) ^ 2 := by
      by_contra h
      rw [bump_of_le (not_lt.1 h)] at hb
      norm_num at hb
    have hR0 : 0 < R := by
      rcases (by positivity : 0 ≤ R).lt_or_eq with h | h
      · exact h
      · linarith [one_lt_bump (show (4 : ℝ) ≤ (R - 4) ^ 2 by rw [← h]; norm_num)]
    obtain ⟨d, hd0, hdb⟩ := exists_hasDerivAt_bump h1
    have hline : HasDerivAt (fun s : ℝ => ((s * a, s * b, (0 : ℝ)) : ℝ × ℝ × ℝ))
        ((1 * a, 1 * b, 0) : ℝ × ℝ × ℝ) 1 :=
      HasDerivAt.prodMk ((hasDerivAt_id (1 : ℝ)).mul_const a)
        (HasDerivAt.prodMk ((hasDerivAt_id (1 : ℝ)).mul_const b) (hasDerivAt_const _ _))
    have hz := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s * a, s * b, (0 : ℝ)) : ℝ × ℝ × ℝ))
      (1 : ℝ) (by simpa using hd) hline)
    have hi : HasDerivAt (fun s : ℝ => (s ^ 2 * R - 4) ^ 2) (4 * R * (R - 4)) 1 := by
      refine ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const R).sub_const 4).pow 2 |>.congr_deriv ?_
      simp
      ring
    have hf := ((hdb.comp_of_eq (1 : ℝ) hi (by simp)).add_const (0 ^ 2 : ℝ)).sub_const 1
    have e : torusFun ∘ (fun s : ℝ => ((s * a, s * b, (0 : ℝ)) : ℝ × ℝ × ℝ)) =
        fun s => (bump ∘ fun s : ℝ => (s ^ 2 * R - 4) ^ 2) s + 0 ^ 2 - 1 := by
      funext s
      simp only [torusFun, Function.comp_apply, hR]
      ring_nf
    rw [e] at hz
    have := hf.unique hz
    simp only [zero_apply] at this
    have h4 : R - 4 ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
    simp [hd0.ne', hR0.ne', h4] at this
  · have hline : HasDerivAt (fun s : ℝ => ((a, b, s) : ℝ × ℝ × ℝ)) ((0, 0, 1) : ℝ × ℝ × ℝ) c :=
      HasDerivAt.prodMk (hasDerivAt_const c a) (HasDerivAt.prodMk (hasDerivAt_const c b) (hasDerivAt_id c))
    have hz := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((a, b, s) : ℝ × ℝ × ℝ)) c hd hline
    have hf : HasDerivAt (fun s : ℝ => bump ((a ^ 2 + b ^ 2 - 4) ^ 2) + s ^ 2 - 1) (2 * c) c := by
      refine (((hasDerivAt_id c).pow 2).const_add _ |>.sub_const 1).congr_deriv ?_
      simp
    have := hf.unique hz
    simp [hc] at this

/-- The exponential of the argument is the direction. -/
theorem coe_exp_arg {z : ℂ} (h : z ≠ 0) : (Circle.exp z.arg : ℂ) = z / ‖z‖ := by
  rw [Circle.coe_exp, eq_div_iff (by simp [h]), mul_comm, Complex.norm_mul_exp_arg_mul_I]

theorem continuous_exp_arg {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => Circle.exp (f x).arg := by
  refine continuous_induced_rng.2 ?_
  refine (hf.div (Complex.continuous_ofReal.comp hf.norm) fun x => by simp [h x]).congr
    fun x => ?_
  exact (coe_exp_arg (h x)).symm

/-- The horizontal part of a point of the torus. -/
def horiz (y : ℝ × ℝ × ℝ) : ℂ := ⟨y.1, y.2.1⟩

/-- The meridional part of a point of the torus. -/
def merid (y : ℝ × ℝ × ℝ) : ℂ := ⟨y.1 ^ 2 + y.2.1 ^ 2 - 4, y.2.2⟩

theorem horiz_ne_zero {y : ℝ × ℝ × ℝ} (hy : y ∈ torus) : horiz y ≠ 0 := fun h => by
  have h1 : y.1 = 0 := congrArg Complex.re h
  have h2 : y.2.1 = 0 := congrArg Complex.im h
  have := (bounds hy.le).1
  norm_num [h1, h2] at this

theorem merid_ne_zero {y : ℝ × ℝ × ℝ} (hy : y ∈ torus) : merid y ≠ 0 := fun h => by
  have h1 : y.1 ^ 2 + y.2.1 ^ 2 - 4 = 0 := congrArg Complex.re h
  have h2 : y.2.2 = 0 := congrArg Complex.im h
  have := bump_add_sq hy
  norm_num [h1, h2, bump_of_le] at this

/-- The two angles of a point of the torus. -/
def angles (y : torus) : Circle × Circle := (Circle.exp (horiz y).arg, Circle.exp (merid y).arg)

theorem continuous_angles : Continuous angles := by
  refine (continuous_exp_arg ?_ fun y => horiz_ne_zero y.2).prodMk
    (continuous_exp_arg ?_ fun y => merid_ne_zero y.2)
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp continuous_subtype_val)
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((show Continuous fun y : ℝ × ℝ × ℝ => (y.1 ^ 2 + y.2.1 ^ 2 - 4, y.2.2) by fun_prop).comp
        continuous_subtype_val)

theorem eq_smul_of_exp_arg_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : Circle.exp z.arg = Circle.exp w.arg) : w = ((‖w‖ / ‖z‖ : ℝ) : ℂ) * z := by
  have h' := congrArg Subtype.val h
  rw [coe_exp_arg hz, coe_exp_arg hw, div_eq_div_iff (by simp [hz]) (by simp [hw])] at h'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (by simp [hz]), ← h', mul_comm]

/-- The equation of the torus increases along rays from the centre of a meridian. -/
theorem ray_lt {u z a : ℝ} (h : bump (u ^ 2) + z ^ 2 = 1) (h0 : 0 ≤ a) (h1 : a < 1) :
    bump ((a * u) ^ 2) + (a * z) ^ 2 < 1 := by
  have ha : a ^ 2 < 1 := by nlinarith
  have hm := monotone_bump (show (a * u) ^ 2 ≤ u ^ 2 by rw [mul_pow]; nlinarith [sq_nonneg u])
  rcases eq_or_ne z 0 with rfl | hz
  · have hu : bump (u ^ 2) = 1 := by simpa using h
    have hu0 : u ≠ 0 := fun e => by simp [e, bump_of_le] at hu
    have := bump_lt_bump (show (a * u) ^ 2 < u ^ 2 by
      rw [mul_pow]; exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hu0) ha) (by linarith)
    simpa using this.trans_eq hu
  · nlinarith [sq_pos_of_ne_zero hz, mul_pow a z 2]

theorem angles_injective : Function.Injective angles := by
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
  have hk := eq_smul_of_exp_arg_eq (merid_ne_zero hy) (merid_ne_zero hy') (congrArg Prod.snd h)
  set a := ‖merid y'‖ / ‖merid y‖
  have e1 : y'.1 ^ 2 + y'.2.1 ^ 2 - 4 = a * (y.1 ^ 2 + y.2.1 ^ 2 - 4) := by
    simpa [merid] using congrArg Complex.re hk
  have e2 : y'.2.2 = a * y.2.2 := by simpa [merid] using congrArg Complex.im hk
  have ha0 : 0 < a := by
    have := merid_ne_zero hy
    have := merid_ne_zero hy'
    positivity
  have ha : a = 1 := by
    rcases lt_trichotomy a 1 with h1 | h1 | h1
    · have := ray_lt (bump_add_sq hy) ha0.le h1
      rw [← e1, ← e2, bump_add_sq hy'] at this
      exact absurd this (lt_irrefl _)
    · exact h1
    · have := ray_lt (bump_add_sq hy') (inv_nonneg.2 ha0.le) (inv_lt_one_of_one_lt₀ h1)
      rw [e1, e2, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul, one_mul,
        bump_add_sq hy] at this
      exact absurd this (lt_irrefl _)
  rw [ha, one_mul] at e1 e2
  have hh := eq_smul_of_exp_arg_eq (horiz_ne_zero hy) (horiz_ne_zero hy') (congrArg Prod.fst h)
  have hn : ‖horiz y'‖ = ‖horiz y‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    exact congrArg Real.sqrt (by simp [horiz, Complex.normSq_mk]; linarith)
  rw [hn, div_self (norm_ne_zero_iff.2 (horiz_ne_zero hy)), Complex.ofReal_one, one_mul] at hh
  exact Subtype.ext (Prod.ext (congrArg Complex.re hh).symm
    (Prod.ext (congrArg Complex.im hh).symm e2.symm))

theorem angles_surjective : Function.Surjective angles := by
  rintro ⟨u, v⟩
  set c := (v : ℂ).re
  set s := (v : ℂ).im
  have hv : c ^ 2 + s ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (v : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have hcont : ContinuousOn (fun a : ℝ => bump ((a * c) ^ 2) + (a * s) ^ 2) (Icc 0 5) :=
    ((contDiff_bump.continuous.comp (by fun_prop)).add (by fun_prop)).continuousOn
  have h5 : 1 ≤ bump ((5 * c) ^ 2) + (5 * s) ^ 2 := by
    rcases le_or_gt (4 / 25) (c ^ 2) with hc | hc
    · nlinarith [one_lt_bump (show 4 ≤ (5 * c) ^ 2 by linarith), sq_nonneg (5 * s)]
    · nlinarith [bump_nonneg ((5 * c) ^ 2)]
  obtain ⟨a, ⟨ha, -⟩, he⟩ := intermediate_value_Icc (by norm_num) hcont
    ⟨by simp [bump_of_le], h5⟩
  simp only at he
  have ha' : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · simp [← h, bump_of_le] at he
  have hρ : 0 < 4 + a * c := by
    by_contra h
    nlinarith [one_lt_bump (show 4 ≤ (a * c) ^ 2 by nlinarith), sq_nonneg (a * s)]
  set r := √(4 + a * c)
  have hr : 0 < r := Real.sqrt_pos.2 hρ
  have hsum : (r * (u : ℂ).re) ^ 2 + (r * (u : ℂ).im) ^ 2 - 4 = a * c := by
    rw [mul_pow, mul_pow, ← mul_add, hu, mul_one, Real.sq_sqrt hρ.le]
    exact add_sub_cancel_left _ _
  refine ⟨⟨(r * (u : ℂ).re, r * (u : ℂ).im, a * s), ?_⟩, ?_⟩
  · show bump (((r * (u : ℂ).re) ^ 2 + (r * (u : ℂ).im) ^ 2 - 4) ^ 2) + (a * s) ^ 2 - 1 = 0
    simp only [hsum, he, sub_self]
  · have key : ∀ {b : ℝ} (z : Circle), 0 < b → Circle.exp ((b : ℂ) * z).arg = z :=
      fun {b} z hb => by
      apply Subtype.ext
      rw [coe_exp_arg (mul_ne_zero (by simp [hb.ne']) z.coe_ne_zero), norm_mul, Circle.norm_coe,
        mul_one, Complex.norm_real, Real.norm_of_nonneg hb.le,
        mul_div_cancel_left₀ _ (by simp [hb.ne'])]
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (key u hr)
      exact congrArg (fun z : ℂ => Circle.exp z.arg)
        (Complex.ext (by simp [horiz]) (by simp [horiz]))
    · refine Eq.trans ?_ (key v ha')
      exact congrArg (fun z : ℂ => Circle.exp z.arg)
        (Complex.ext (by simp [merid, hsum, c]) (by simp [merid, s]))

theorem isCompact_torus : IsCompact torus := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq contDiff_torusFun.continuous continuous_const) ?_
  refine (isBounded_iff_forall_norm_le).2 ⟨3, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := bounds (le_of_eq hy)
  have h3 : y.1 ^ 2 + y.2.1 ^ 2 < 6 := by nlinarith
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
    abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

instance : CompactSpace torus := isCompact_iff_compactSpace.1 isCompact_torus

/-- The torus is the product of two circles. -/
def anglesHomeomorph : torus ≃ₜ Circle × Circle :=
  continuous_angles.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective angles ⟨angles_injective, angles_surjective⟩)

/-- The torus without the open ball of radius `1/10` around `(2, 0, 1)`. -/
def punctured : Set torus :=
  {y | 1 / 100 ≤ (y.1.1 - 2) ^ 2 + y.1.2.1 ^ 2 + (y.1.2.2 - 1) ^ 2}

theorem isClosed_punctured : IsClosed punctured :=
  isClosed_le continuous_const (((show Continuous fun y : ℝ × ℝ × ℝ =>
    (y.1 - 2) ^ 2 + y.2.1 ^ 2 + (y.2.2 - 1) ^ 2 by fun_prop)).comp continuous_subtype_val)

/-- The flat disc. -/
def cap (p : closedBall (0 : ℂ) 1 × Unit) : torus :=
  ⟨(2 + (p.1 : ℂ).re / 10, (p.1 : ℂ).im / 10, 1), by
    have := Complex.normSq_eq_norm_sq (p.1 : ℂ)
    rw [Complex.normSq_apply] at this
    have h1 := mem_closedBall_zero_iff.1 p.1.2
    show torusFun _ = 0
    rw [torusFun_eq_of_near (by simp; nlinarith [norm_nonneg (p.1 : ℂ)])]
    simp⟩

theorem continuous_cap : Continuous cap :=
  Continuous.subtype_mk (((Continuous.div_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_fst)) 10).const_add 2).prodMk
    (((Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)).div_const 10).prodMk
      continuous_const)) _

theorem cap_injective : Function.Injective cap := by
  rintro ⟨p, ⟨⟩⟩ ⟨q, ⟨⟩⟩ h
  have h1 := congrArg (fun y : torus => y.1.1) h
  have h2 := congrArg (fun y : torus => y.1.2.1) h
  simp only [cap] at h1 h2
  exact Prod.ext (Subtype.ext (Complex.ext (by linarith) (by linarith))) rfl

theorem cap_mem_punctured_iff (p : closedBall (0 : ℂ) 1 × Unit) :
    cap p ∈ punctured ↔ ‖(p.1 : ℂ)‖ = 1 := by
  have := Complex.normSq_eq_norm_sq (p.1 : ℂ)
  rw [Complex.normSq_apply] at this
  have h1 := mem_closedBall_zero_iff.1 p.1.2
  have h0 := norm_nonneg (p.1 : ℂ)
  constructor
  · intro h
    have h' : (1 : ℝ) / 100 ≤ _ := h
    simp only [cap] at h'
    nlinarith
  · intro h
    show (1 : ℝ) / 100 ≤ _
    simp only [cap]
    rw [h] at this
    nlinarith

theorem mem_punctured_or (y : torus) : y ∈ punctured ∨ ∃ p, cap p = y := by
  by_cases h : y ∈ punctured
  · exact Or.inl h
  have h' : (y.1.1 - 2) ^ 2 + y.1.2.1 ^ 2 + (y.1.2.2 - 1) ^ 2 < 1 / 100 := not_le.1 h
  have h0 := torusFun_eq_of_near (y := y.1) (by linarith)
  rw [show torusFun y.1 = 0 from y.2] at h0
  have hz : y.1.2.2 = 1 := by
    rcases sq_eq_one_iff.1 (by linarith : y.1.2.2 ^ 2 = 1) with e | e
    · exact e
    · rw [e] at h'; nlinarith [sq_nonneg (y.1.1 - 2), sq_nonneg y.1.2.1]
  refine Or.inr ⟨(⟨⟨10 * (y.1.1 - 2), 10 * y.1.2.1⟩, ?_⟩, ()), ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    nlinarith [sq_nonneg (y.1.2.2 - 1)]
  · exact Subtype.ext (Prod.ext (by simp [cap]) (Prod.ext (by simp [cap]) hz.symm))

open AlgebraicTopology in
/-- **The Euler characteristic of the punctured torus is `-1`.** -/
theorem eulerCharacteristic_punctured :
    AlgebraicTopology.eulerCharacteristic punctured = -1 := by
  have hC : ∃ N, IsHomologyFinite Circle N :=
    ⟨_, (isHomologyFinite_sphere 1).of_homotopyEquiv Circle.homeomorphEuclideanSphere.toHomotopyEquiv⟩
  obtain ⟨N, hN⟩ := hC
  obtain ⟨hT, hT0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hN
  have hX := hT.of_homotopyEquiv anglesHomeomorph.toHomotopyEquiv
  have hU : IsHomologyFinite Unit 1 := isHomologyFinite_of_contractibleSpace
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles (m := 1) isClosed_punctured
    (fun _ => cap) (fun _ => continuous_cap)
    (fun i j p q h => ⟨Subsingleton.elim i j, cap_injective h⟩)
    (fun y => (mem_punctured_or y).imp_right fun ⟨p, h⟩ => ⟨0, p, h⟩)
    (fun _ p => cap_mem_punctured_iff p) hU
  have h := hχ (hiff.2 ⟨_, hX⟩)
  rw [eulerCharacteristic_eq_of_homeomorph anglesHomeomorph, hT0,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Unit] at h
  simp at h
  linarith

/-- The punctured torus is connected. -/
theorem isConnected_punctured : IsConnected punctured := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hcirc : IsPreconnected (range fun z : Circle =>
      cap (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, ())) :=
    @isPreconnected_range Circle _ _ _ _ _ (continuous_cap.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  have hsub : (range fun z : Circle =>
      cap (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, ())) ⊆ punctured := by
    rintro _ ⟨z, rfl⟩
    exact (cap_mem_punctured_iff _).2 (Circle.norm_coe z)
  refine ⟨⟨_, hsub (mem_range_self 1)⟩, isPreconnected_closed_iff.2 fun t t' ht ht' hcov hm hm' => ?_⟩
  by_contra hne
  have hd : ∀ x ∈ punctured, x ∈ t → x ∉ t' := fun x hx h h' => hne ⟨x, hx, h, h'⟩
  have : ConnectedSpace torus := anglesHomeomorph.symm.surjective.connectedSpace
    anglesHomeomorph.symm.continuous
  -- the cap joins whichever side contains the rim
  have key : ∀ s s' : Set torus, IsClosed s → IsClosed s' → punctured ⊆ s ∪ s' →
      (punctured ∩ s').Nonempty → (∀ x ∈ punctured, x ∈ s → x ∉ s') →
      ¬ (range fun z : Circle =>
        cap (⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, ())) ⊆ s := by
    intro s s' hs hs' hc hn hdis hC
    have hcapcl : IsClosed (range cap) := (isCompact_range continuous_cap).isClosed
    obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 isPreconnected_univ
      (punctured ∩ s ∪ range cap) (punctured ∩ s')
      ((isClosed_punctured.inter hs).union hcapcl) (isClosed_punctured.inter hs')
      (fun y _ => by
        rcases mem_punctured_or y with h | ⟨p, rfl⟩
        · rcases hc h with h' | h'
          · exact Or.inl (Or.inl ⟨h, h'⟩)
          · exact Or.inr ⟨h, h'⟩
        · exact Or.inl (Or.inr (mem_range_self p)))
      (by rw [univ_inter]; exact ⟨_, Or.inr (mem_range_self (⟨0, by simp⟩, ()))⟩)
      (by rw [univ_inter]; exact hn)
    rcases hx with ⟨h1, h2⟩ | ⟨p, rfl⟩
    · exact hdis x h1 h2 hx'.2
    · refine hdis _ hx'.1 (hC ⟨⟨p.1, mem_sphere_zero_iff_norm.2
        ((cap_mem_punctured_iff p).1 hx'.1)⟩, rfl⟩) hx'.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hcirc t t' ht ht' (hsub.trans hcov)
    (Set.eq_empty_iff_forall_notMem.2 fun x hx => hd x (hsub hx.1) hx.2.1 hx.2.2) with h | h
  · exact key t t' ht ht' hcov hm' hd h
  · exact key t' t ht' ht (by rwa [union_comm]) hm (fun x hx h h' => hd x hx h' h) h

end FoamCat.FlatSpotTorus

end
