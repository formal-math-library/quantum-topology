/-
Germs of maps along a circle in the product of the plane and a plane of normal directions.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Germs along a circle

Let `G` be a smooth map of `ℂ × ℝ × ℝ` which carries a circle `|z| = r` of the plane to itself in
its direction, whose differential along the circle is triangular with positive diagonal in the
directions along the circle, radially and along the two further axes, and which keeps the sides of
the hyperplane where the last coordinate vanishes.  In the coordinates `(log z, t, d)` the straight
path from the identity to `G` consists of maps of the same kind, so near the circle `G` is the end
of an isotopy with support near the circle.

## Main results

* `FurtherNotions.RelativeHandlebody.HalfTube.exists_supportedFamily_sphere`: the isotopy from the
  identity to the germ of `G`.
* `FurtherNotions.RelativeHandlebody.HalfTube.exists_supportedFamily_scale`: an isotopy that changes the
  radius of a circle.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.HalfTube

/-! ### Points of the unit circle -/

/-- The point of the unit circle after `t` turns. -/
def turn (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

/-- The points of the unit circle are not zero. -/
theorem turn_ne_zero (t : ℝ) : turn t ≠ 0 := Complex.exp_ne_zero _

/-- The point after `s + t` turns is the product of the points after `s` and after `t` turns. -/
theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  rw [turn, turn, turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The point after `t` turns has absolute value `1`. -/
theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := by
  rw [turn, show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The points after `s` and after `t` turns are equal exactly when `s` and `t` differ by an
integer. -/
theorem turn_eq_turn_iff {s t : ℝ} : turn s = turn t ↔ ∃ k : ℤ, s = t + k := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (2 * Real.pi * Complex.I : ℂ) * s = (2 * Real.pi * Complex.I) * (t + k) := by
      linear_combination h
    exact_mod_cast mul_left_cancel₀ hpi h1
  · rw [h]
    push_cast
    ring

/-- The point of the unit circle in the direction of a complex number. -/
theorem turn_arg (z : ℂ) : turn (z.arg / (2 * Real.pi)) = Complex.exp (z.arg * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [turn]
  congr 1
  push_cast
  field_simp

/-- Every complex number is the product of its absolute value and a point of the unit circle. -/
theorem exists_turn (z : ℂ) : ∃ t : ℝ, z = ‖z‖ * turn t :=
  ⟨z.arg / (2 * Real.pi), by rw [turn_arg, Complex.norm_mul_exp_arg_mul_I]⟩

/-- The points of a circle of the plane in `ℂ × ℝ × ℝ`. -/
theorem exists_eq_of_mem_sphere {r : ℝ} {x : ℂ × ℝ × ℝ}
    (hx : x ∈ sphere (0 : ℂ) r ×ˢ {(0 : ℝ × ℝ)}) : ∃ t, x = (r * turn t, 0, 0) := by
  obtain ⟨t, ht⟩ := exists_turn x.1
  refine ⟨t, Prod.ext ?_ hx.2⟩
  rw [ht, mem_sphere_zero_iff_norm.1 hx.1]

/-! ### The angle by which a map of the circle turns -/

variable {φ : ℝ → ℝ}

/-- A lift of a map of the circle commutes with the translations by integers. -/
theorem apply_add_int (h : ∀ t, φ (t + 1) = φ t + 1) (t : ℝ) (k : ℤ) : φ (t + k) = φ t + k :=
  AddConstMapClass.map_add_int (⟨φ, h⟩ : AddConstMap ℝ ℝ 1 1) t k

/-- The angle by which a map of the circle with lift `φ` turns the direction of `z`. -/
def turning (φ : ℝ → ℝ) (z : ℂ) : ℝ :=
  2 * Real.pi * (φ (z.arg / (2 * Real.pi)) - z.arg / (2 * Real.pi))

/-- The turning angle at the point of the circle of radius `r` after `t` turns. -/
theorem turning_mul_turn (h : ∀ t, φ (t + 1) = φ t + 1) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    turning φ (r * turn t) = 2 * Real.pi * (φ t - t) := by
  set z : ℂ := r * turn t with hz
  have hn : ‖z‖ = r := by rw [hz, norm_mul, norm_turn, mul_one, Complex.norm_of_nonneg hr.le]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z.arg / (2 * Real.pi) = t + k := by
    refine turn_eq_turn_iff.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') ?_)
    rw [turn_arg, ← hz]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hn]
  rw [turning, hk, apply_add_int h]
  ring

/-- Turning the point after `t` turns by its turning angle gives the point after `φ t` turns. -/
theorem mul_exp_turning (h : ∀ t, φ (t + 1) = φ t + 1) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r * turn t * Complex.exp (turning φ (r * turn t) * Complex.I) = r * turn (φ t) := by
  have h1 : Complex.exp (turning φ (r * turn t) * Complex.I) = turn (φ t - t) := by
    rw [turning_mul_turn h hr, turn]
    congr 1
    push_cast
    ring
  rw [h1, mul_assoc, ← turn_add, add_sub_cancel]

/-- The turning angle is continuous off the origin. -/
theorem continuousAt_turning (hφ : Continuous φ) (h : ∀ t, φ (t + 1) = φ t + 1) {z : ℂ}
    (hz : z ≠ 0) : ContinuousAt (turning φ) z := by
  obtain ⟨t, ht⟩ := exists_turn z
  have hlocal : ContinuousAt (fun w : ℂ => t + (w / turn t).arg / (2 * Real.pi)) z := by
    have h1 : z / turn t ∈ Complex.slitPlane := by
      rw [ht, mul_div_cancel_right₀ _ (turn_ne_zero t)]
      exact Or.inl (by simpa using hz)
    have h2 : ContinuousAt (fun w : ℂ => (w / turn t).arg) z :=
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg h1)
        (continuousAt_id.div_const _)
    exact continuousAt_const.add (h2.div_const _)
  have h3 : ContinuousAt (fun w : ℂ => 2 * Real.pi * (φ (t + (w / turn t).arg / (2 * Real.pi)) -
      (t + (w / turn t).arg / (2 * Real.pi)))) z :=
    ((hφ.continuousAt.comp hlocal).sub hlocal).const_mul _
  refine h3.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have h4 : w = ‖w‖ * turn (t + (w / turn t).arg / (2 * Real.pi)) := by
    have h5 := Complex.norm_mul_exp_arg_mul_I (w / turn t)
    rw [norm_div, norm_turn, div_one] at h5
    rw [turn_add, turn_arg, mul_left_comm, h5, mul_div_cancel₀ _ (turn_ne_zero t)]
  conv_rhs => rw [h4]
  rw [turning_mul_turn h (norm_pos_iff.2 hw)]

/-! ### The logarithm of the quotient of a map and the identity -/

variable {G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}

/-- The logarithm near a circle of the quotient of the first coordinates of `G x` and `x`. -/
def quotientLog (G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ) (φ : ℝ → ℝ) (x : ℂ × ℝ × ℝ) : ℂ :=
  turning φ x.1 * Complex.I +
    Complex.log ((G x).1 / (x.1 * Complex.exp (turning φ x.1 * Complex.I)))

/-- The first coordinate of `G x` is that of `x` times the exponential of the logarithm of the
quotient. -/
theorem mul_exp_quotientLog {x : ℂ × ℝ × ℝ} (hx : x.1 ≠ 0) (hG : (G x).1 ≠ 0) :
    x.1 * Complex.exp (quotientLog G φ x) = (G x).1 := by
  have h0 : x.1 * Complex.exp (turning φ x.1 * Complex.I) ≠ 0 :=
    mul_ne_zero hx (Complex.exp_ne_zero _)
  rw [quotientLog, Complex.exp_add, Complex.exp_log (div_ne_zero hG h0), ← mul_assoc,
    mul_div_cancel₀ _ h0]

/-- On the circle the logarithm is the angle by which `φ` turns. -/
theorem quotientLog_mul_turn (h : ∀ t, φ (t + 1) = φ t + 1) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : (G (r * turn t, 0, 0)).1 = r * turn (φ t)) :
    quotientLog G φ (r * turn t, 0, 0) = 2 * Real.pi * (φ t - t) * Complex.I := by
  have h2 : (r * turn (φ t) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (turn_ne_zero _)
  rw [quotientLog, mul_exp_turning h hr, ht, div_self h2, Complex.log_one, add_zero,
    turning_mul_turn h hr]
  push_cast
  ring

/-- Near a point of the circle the logarithm of the quotient is a principal logarithm up to a
constant. -/
theorem eventually_quotientLog_eq (hφ : Continuous φ) (h : ∀ t, φ (t + 1) = φ t + 1)
    (hG : Continuous G) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : (G (r * turn t, 0, 0)).1 = r * turn (φ t)) :
    ∀ᶠ x in 𝓝 ((r * turn t, 0, 0) : ℂ × ℝ × ℝ), quotientLog G φ x =
      2 * Real.pi * (φ t - t) * Complex.I + Complex.log ((G x).1 / (x.1 * turn (φ t - t))) := by
  set x₀ : ℂ × ℝ × ℝ := (r * turn t, 0, 0) with hx₀
  have h0 : x₀.1 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (turn_ne_zero t)
  have hc : ContinuousAt (fun x : ℂ × ℝ × ℝ => turning φ x.1) x₀ :=
    ContinuousAt.comp (g := turning φ) (continuousAt_turning hφ h h0) continuousAt_fst
  set w : ℂ × ℝ × ℝ → ℂ := fun x => (G x).1 / (x.1 * Complex.exp (turning φ x.1 * Complex.I))
  have hw0 : w x₀ = 1 := by
    show (G x₀).1 / (r * turn t * Complex.exp (turning φ (r * turn t) * Complex.I)) = 1
    rw [mul_exp_turning h hr, ht,
      div_self (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (turn_ne_zero _))]
  have hwc : ContinuousAt w x₀ := by
    refine hG.fst.continuousAt.div (continuousAt_fst.mul ?_)
      (mul_ne_zero h0 (Complex.exp_ne_zero _))
    exact Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp hc).mul_const _)
  have harg : ∀ᶠ x in 𝓝 x₀, |(w x).arg| < 1 := by
    have h1 : ContinuousAt (fun x => |(w x).arg|) x₀ := by
      refine (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) hwc).abs
      rw [hw0]
      exact Complex.one_mem_slitPlane
    exact h1.tendsto.eventually_lt_const (by simp [hw0])
  have hδ : ∀ᶠ x in 𝓝 x₀, |turning φ x.1 - turning φ x₀.1| < 1 :=
    (hc.sub continuousAt_const).abs.tendsto.eventually_lt_const (by simp)
  filter_upwards [harg, hδ, hwc.eventually_ne (by rw [hw0]; exact one_ne_zero)] with x h1 h2 h3
  have h4 : turning φ x₀.1 = 2 * Real.pi * (φ t - t) := turning_mul_turn h hr t
  set δ : ℝ := turning φ x.1 - turning φ x₀.1 with hδx
  have h5 : (G x).1 / (x.1 * turn (φ t - t)) = Complex.exp (Complex.log (w x) + δ * Complex.I) := by
    have h6 : turn (φ t - t) * Complex.exp (δ * Complex.I) =
        Complex.exp (turning φ x.1 * Complex.I) := by
      rw [turn, ← Complex.exp_add, hδx, h4]
      congr 1
      push_cast
      ring
    rw [Complex.exp_add, Complex.exp_log h3]
    show _ = (G x).1 / (x.1 * Complex.exp (turning φ x.1 * Complex.I)) * _
    rw [← h6]
    have h7 := turn_ne_zero (φ t - t)
    have h8 := Complex.exp_ne_zero (δ * Complex.I)
    by_cases hx : x.1 = 0
    · simp [hx]
    · field_simp
  rw [h5, Complex.log_exp]
  · show turning φ x.1 * Complex.I + Complex.log (w x) = _
    have h6 : (turning φ x.1 : ℂ) = 2 * Real.pi * (φ t - t) + δ := by
      rw [hδx, h4]
      push_cast
      ring
    rw [h6]
    ring
  all_goals
    simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re]
    have h7 := abs_lt.1 h1
    have h8 := abs_lt.1 h2
    have h9 := Real.two_le_pi
    linarith [h7.1, h7.2, h8.1, h8.2]

/-- Near a point of the circle the logarithm of the quotient is smooth. -/
theorem eventually_contDiffAt_quotientLog (hφ : Continuous φ) (h : ∀ t, φ (t + 1) = φ t + 1)
    (hG : ContDiff ℝ ∞ G) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : (G (r * turn t, 0, 0)).1 = r * turn (φ t)) :
    ∀ᶠ x in 𝓝 ((r * turn t, 0, 0) : ℂ × ℝ × ℝ), ContDiffAt ℝ ∞ (quotientLog G φ) x := by
  set x₀ : ℂ × ℝ × ℝ := (r * turn t, 0, 0) with hx₀
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h0 : x₀.1 * turn (φ t - t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr' (turn_ne_zero t)) (turn_ne_zero _)
  have hone : (G x₀).1 / (x₀.1 * turn (φ t - t)) = 1 := by
    rw [ht]
    show r * turn (φ t) / (r * turn t * turn (φ t - t)) = 1
    rw [mul_assoc, ← turn_add, add_sub_cancel, div_self (mul_ne_zero hr' (turn_ne_zero _))]
  have hc : ContinuousAt (fun x : ℂ × ℝ × ℝ => (G x).1 / (x.1 * turn (φ t - t))) x₀ :=
    hG.continuous.fst.continuousAt.div (continuousAt_fst.mul_const _) h0
  have hs : ∀ᶠ x in 𝓝 x₀, (G x).1 / (x.1 * turn (φ t - t)) ∈ Complex.slitPlane :=
    hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
      show (G x₀).1 / (x₀.1 * turn (φ t - t)) ∈ _
      rw [hone]
      exact Complex.one_mem_slitPlane))
  have hne : ∀ᶠ x : ℂ × ℝ × ℝ in 𝓝 x₀, x.1 * turn (φ t - t) ≠ 0 :=
    (continuousAt_fst.mul_const _).eventually_ne h0
  filter_upwards [(eventually_quotientLog_eq hφ h hG.continuous hr ht).eventually_nhds, hs, hne]
    with x h1 h2 h3
  refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const.add ?_) h1
  have h5 : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ × ℝ => (G x).1 / (x.1 * turn (φ t - t))) x := by
    simp only [div_eq_mul_inv]
    exact hG.fst.contDiffAt.mul ((contDiffAt_fst.mul contDiffAt_const).inv h3)
  exact ContDiffAt.comp (g := Complex.log)
    (f := fun x : ℂ × ℝ × ℝ => (G x).1 / (x.1 * turn (φ t - t))) x
    ((Complex.contDiffAt_log h2).restrict_scalars ℝ) h5

/-! ### The straight path in logarithmic coordinates -/

/-- The straight path, in logarithmic coordinates, from the identity to `G`. -/
def logPath (G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ) (φ : ℝ → ℝ) (s : ℝ) (x : ℂ × ℝ × ℝ) : ℂ × ℝ × ℝ :=
  (x.1 * Complex.exp (s * quotientLog G φ x), (1 - s) • x.2 + s • (G x).2)

/-- On the circle the straight path moves the point after `t` turns straight on to the point after
`φ t` turns. -/
theorem logPath_mul_turn (h : ∀ t, φ (t + 1) = φ t + 1) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : G (r * turn t, 0, 0) = (r * turn (φ t), 0, 0)) (s : ℝ) :
    logPath G φ s (r * turn t, 0, 0) = (r * turn ((1 - s) * t + s * φ t), 0, 0) := by
  have h1 : Complex.exp (s * quotientLog G φ (r * turn t, 0, 0)) = turn (s * (φ t - t)) := by
    rw [quotientLog_mul_turn h hr (by rw [ht]), turn]
    congr 1
    push_cast
    ring
  have h2 : (1 - s) * t + s * φ t = t + s * (φ t - t) := by ring
  rw [logPath, h1, ht, h2, turn_add]
  simp [mul_assoc]

/-- The differential of the path is the straight path of differentials, in logarithmic
coordinates. -/
theorem fderiv_logPath {x : ℂ × ℝ × ℝ} (hx : x.1 ≠ 0) (hGx : (G x).1 ≠ 0)
    (hG : DifferentiableAt ℝ G x) (hQ : DifferentiableAt ℝ (quotientLog G φ) x) (s : ℝ)
    (v : ℂ × ℝ × ℝ) : fderiv ℝ (logPath G φ s) x v =
      (x.1 * Complex.exp (s * quotientLog G φ x) *
        ((1 - s) * (v.1 / x.1) + s * ((fderiv ℝ G x v).1 / (G x).1)),
        (1 - s) • v.2 + s • (fderiv ℝ G x v).2) := by
  have h1 : ∀ s : ℝ,
      HasFDerivAt (fun y : ℂ × ℝ × ℝ => y.1 * Complex.exp (s * quotientLog G φ y)) _ x :=
    fun s => hasFDerivAt_fst.mul ((hQ.hasFDerivAt.const_mul (s : ℂ)).cexp)
  have h2 : HasFDerivAt (fun y : ℂ × ℝ × ℝ => (1 - s) • y.2 + s • (G y).2) _ x :=
    (hasFDerivAt_snd.const_smul (1 - s)).add (hG.hasFDerivAt.snd.const_smul s)
  have h3 : (fderiv ℝ G x v).1 = Complex.exp (quotientLog G φ x) *
      (v.1 + x.1 * fderiv ℝ (quotientLog G φ) x v) := by
    have h4 : (fun y : ℂ × ℝ × ℝ => y.1 * Complex.exp ((1 : ℝ) * quotientLog G φ y)) =ᶠ[𝓝 x]
        fun y => (G y).1 := by
      filter_upwards [continuousAt_fst.eventually_ne hx, hG.continuousAt.fst.eventually_ne hGx]
        with y h5 h6
      rw [Complex.ofReal_one, one_mul, mul_exp_quotientLog h5 h6]
    have h5 := congrArg (fun L => L v)
      (hG.hasFDerivAt.fst.unique ((h1 1).congr_of_eventuallyEq h4.symm))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', Complex.ofReal_one,
      one_mul, one_smul, add_apply, smul_apply, smul_eq_mul] at h5
    rw [h5]
    ring
  refine (congrArg (fun L => L v) ((h1 s).prodMk h2).fderiv).trans ?_
  rw [h3, ← mul_exp_quotientLog (φ := φ) hx hGx]
  have h5 := Complex.exp_ne_zero (quotientLog G φ x)
  refine Prod.ext ?_ (by simp)
  simp
  field_simp
  ring

/-! ### The isotopies -/

/-- The coordinates of a vector at a point off the axis. -/
theorem eq_add_smul {z : ℂ} (hz : z ≠ 0) (v : ℂ × ℝ × ℝ) :
    v = (v.1 / z).re • ((z, 0, 0) : ℂ × ℝ × ℝ) +
      (v.1 / z).im • ((z * Complex.I, 0, 0) : ℂ × ℝ × ℝ) +
      v.2.1 • ((0, 1, 0) : ℂ × ℝ × ℝ) + v.2.2 • ((0, 0, 1) : ℂ × ℝ × ℝ) := by
  refine Prod.ext ?_ (by simp)
  have h : v.1 = ((v.1 / z).re + (v.1 / z).im * Complex.I) * z := by
    rw [Complex.re_add_im, div_mul_cancel₀ _ hz]
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Complex.real_smul]
  linear_combination h

/-- An isotopy keeps the sides of the hyperplane where the last coordinate vanishes. -/
theorem sign_eq_of_keepsSides {f Θ : ℝ → ℂ × ℝ × ℝ → ℂ × ℝ × ℝ} {W : Set (ℂ × ℝ × ℝ)}
    (hside : ∀ ℓ : ℂ × ℝ × ℝ →L[ℝ] ℝ, ∀ a : ℝ, ∀ e : ℂ × ℝ × ℝ, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (f r y) = a ↔ ℓ y = a) → Manifold.KeepsSides ℓ a Θ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, (f s y).2.2 = 0 ↔ y.2.2 = 0) (t : ℝ) (x : ℂ × ℝ × ℝ) :
    SignType.sign (Θ t x).2.2 = SignType.sign x.2.2 := by
  set ℓ : ℂ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))
  have h1 : ‖ℓ‖ ≤ 1 := ℓ.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (norm_snd_le x.2).trans (norm_snd_le x)
  have h2 := hside ℓ 0 (0, 0, 1) rfl (by
    have h3 : ‖((0, 0, 1) : ℂ × ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    rwa [h3, mul_one]) h t x
  rwa [sub_zero, sub_zero] at h2

/-- Convex combinations of positive numbers are positive. -/
theorem convex_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - s) * a + s * b :=
  convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

/-- **Germs along a circle.**  A map that carries a circle of the plane to itself, has triangular
differentials with positive diagonal there and keeps the sides of the hyperplane where the last
coordinate vanishes is near the circle the end of an isotopy with support near the circle. -/
theorem exists_supportedFamily_sphere (hG : ContDiff ℝ ∞ G) (hφ : Continuous φ)
    (hφ1 : ∀ t, φ (t + 1) = φ t + 1) (hφ2 : StrictMono φ) {r : ℝ} (hr : 0 < r)
    (hK : ∀ t, G (r * turn t, 0, 0) = (r * turn (φ t), 0, 0))
    (h1 : ∀ t, ∃ a : ℝ, 0 < a ∧ fderiv ℝ G (r * turn t, 0, 0) (r * turn t * Complex.I, 0, 0) =
      (r * turn (φ t) * (a * Complex.I), 0, 0))
    (h2 : ∀ t, ∃ c δ : ℝ, 0 < δ ∧ fderiv ℝ G (r * turn t, 0, 0) (r * turn t, 0, 0) =
      (r * turn (φ t) * (δ + c * Complex.I), 0, 0))
    (h3 : ∀ t, 0 < (fderiv ℝ G (r * turn t, 0, 0) (0, 1, 0)).2.1 ∧
      (fderiv ℝ G (r * turn t, 0, 0) (0, 1, 0)).2.2 = 0)
    (h4 : ∀ t, 0 < (fderiv ℝ G (r * turn t, 0, 0) (0, 0, 1)).2.2)
    (hs : ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) r ×ˢ {(0 : ℝ × ℝ)}),
      SignType.sign (G x).2.2 = SignType.sign x.2.2)
    {O : Set (ℂ × ℝ × ℝ)} (hO : IsOpen O) (hKO : sphere (0 : ℂ) r ×ˢ {(0 : ℝ × ℝ)} ⊆ O) :
    ∃ Θ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) r ×ˢ {(0 : ℝ × ℝ)}), Θ 1 x = G x := by
  set K : Set (ℂ × ℝ × ℝ) := sphere (0 : ℂ) r ×ˢ {(0 : ℝ × ℝ)}
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hne : ∀ t, (r * turn t : ℂ) ≠ 0 := fun t => mul_ne_zero hr' (turn_ne_zero t)
  -- a neighbourhood on which the path is smooth
  obtain ⟨W, hW, hKW, hW'⟩ : ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W,
      ContDiffAt ℝ ∞ (quotientLog G φ) x ∧ x.1 ≠ 0 ∧ (G x).1 ≠ 0 ∧
        SignType.sign (G x).2.2 = SignType.sign x.2.2 := by
    refine eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 fun x hx => ?_)
    have hsx := eventually_nhdsSet_iff_forall.1 hs x hx
    obtain ⟨t, rfl⟩ := exists_eq_of_mem_sphere hx
    exact (eventually_contDiffAt_quotientLog hφ hφ1 hG hr (by rw [hK])).and
      ((continuousAt_fst.eventually_ne (hne t)).and
        ((hG.continuous.continuousAt.fst.eventually_ne (by rw [hK]; exact hne _)).and hsx))
  have hf : ContDiffOn ℝ ∞ (uncurry (logPath G φ)) (univ ×ˢ W) := by
    refine ContDiffOn.prodMk ?_ ?_
    · refine contDiffOn_snd.fst.mul (ContDiffOn.cexp ((Complex.ofRealCLM.contDiff.comp
        contDiff_fst).contDiffOn.mul ?_))
      exact fun p hp => (ContDiffAt.comp (g := quotientLog G φ) p (hW' p.2 hp.2).1
        contDiffAt_snd).contDiffWithinAt
    · exact (((contDiff_const.sub contDiff_fst).smul contDiff_snd.snd).add
        (contDiff_fst.smul (hG.comp contDiff_snd).snd)).contDiffOn
  -- the maps of the path are injective on the circle
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (logPath G φ s) K := by
    intro s hs x hx y hy hxy
    obtain ⟨t, rfl⟩ := exists_eq_of_mem_sphere hx
    obtain ⟨t', rfl⟩ := exists_eq_of_mem_sphere hy
    rw [logPath_mul_turn hφ1 hr (hK t), logPath_mul_turn hφ1 hr (hK t')] at hxy
    obtain ⟨k, hk⟩ := turn_eq_turn_iff.1 (mul_left_cancel₀ hr' (congrArg Prod.fst hxy))
    have hmono : StrictMono fun t => (1 - s) * t + s * φ t := fun t t' h => by
      linarith [convex_pos hs (sub_pos.2 h) (sub_pos.2 (hφ2 h))]
    have h5 : t = t' + k := hmono.injective (by
      simp only [hk, apply_add_int hφ1]
      ring)
    rw [h5, turn_eq_turn_iff.2 ⟨k, rfl⟩]
  -- and have bijective differentials there
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (logPath G φ s) y) := by
    intro s hs y hy
    obtain ⟨hQ, hy1, hGy, -⟩ := hW' y (hKW hy)
    have hd := fderiv_logPath hy1 hGy (hG.differentiable (by simp) y)
      (hQ.differentiableAt (by simp)) s
    obtain ⟨t, rfl⟩ := exists_eq_of_mem_sphere hy
    set x : ℂ × ℝ × ℝ := (r * turn t, 0, 0)
    have hzero : ∀ {a b : ℝ}, 0 < a → (1 - s) * b + s * (a * b) = 0 → b = 0 := by
      intro a b ha hb
      refine (mul_eq_zero.1 ?_).resolve_left (convex_pos hs one_pos ha).ne'
      linear_combination hb
    have hi : Injective (fderiv ℝ (logPath G φ s) x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hd] at hv
      obtain ⟨a, ha, h1a⟩ := h1 t
      obtain ⟨c, δ, hδ, h2c⟩ := h2 t
      obtain ⟨h3a, h3b⟩ : 0 < (fderiv ℝ G x (0, 1, 0)).2.1 ∧ (fderiv ℝ G x (0, 1, 0)).2.2 = 0 :=
        h3 t
      have h4a : 0 < (fderiv ℝ G x (0, 0, 1)).2.2 := h4 t
      have hv' := eq_add_smul (hne t) v
      set ζ : ℂ := v.1 / (r * turn t)
      have hD : fderiv ℝ G x v = ζ.re • (r * turn (φ t) * (δ + c * Complex.I), 0, 0) +
          ζ.im • (r * turn (φ t) * (a * Complex.I), 0, 0) + v.2.1 • fderiv ℝ G x (0, 1, 0) +
          v.2.2 • fderiv ℝ G x (0, 0, 1) := by
        conv_lhs => rw [hv']
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1a, h2c]
      have h6 : v.2.2 = 0 := by
        refine hzero h4a ?_
        have h5 := congrArg (fun w : ℂ × ℝ × ℝ => w.2.2) hv
        rw [hD] at h5
        simp [h3b] at h5
        linarith
      have h8 : v.2.1 = 0 := by
        refine hzero h3a ?_
        have h7 := congrArg (fun w : ℂ × ℝ × ℝ => w.2.1) hv
        rw [hD, h6] at h7
        simp at h7
        linarith
      have h9 := congrArg Prod.fst hv
      rw [hD, h6, h8, hK] at h9
      have h10 : (1 - s) * ζ + s * (ζ.re * (δ + c * Complex.I) + ζ.im * (a * Complex.I)) = 0 := by
        have h11 := (mul_eq_zero.1 h9).resolve_left (mul_ne_zero (hne t) (Complex.exp_ne_zero _))
        have h12 := turn_ne_zero (φ t)
        simp only [Prod.smul_mk, Complex.real_smul, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero,
          zero_smul] at h11
        rw [← h11]
        field_simp
      have h11 := congrArg Complex.re h10
      have h12 := congrArg Complex.im h10
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, Complex.add_im, Complex.mul_im,
        zero_add, Complex.zero_re, Complex.zero_im] at h11 h12
      have h13 : ζ.re = 0 := hzero hδ (by linarith)
      have h14 : ζ.im = 0 := hzero ha (by
        rw [h13] at h12
        linarith)
      rw [hv', h6, h8, h13, h14]
      simp
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (logPath G φ s) x).toLinearMap)).1 hi⟩
  obtain ⟨Θ, τ, hΘ, hside, -, -, -, hτ1, -, hΘG⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (V := ∅)
      ((isCompact_sphere (0 : ℂ) r).prod isCompact_singleton) hW hKW hf
      (fun y _ => by simp [logPath]) hO isOpen_empty (fun _ y hy => hy.1.elim) hinj hder
      (fun s _ y hy => by
        obtain ⟨t, rfl⟩ := exists_eq_of_mem_sphere hy
        rw [logPath_mul_turn hφ1 hr (hK t)]
        refine Or.inl (hKO ⟨?_, rfl⟩)
        rw [mem_sphere_zero_iff_norm, norm_mul, norm_turn, mul_one, Complex.norm_of_nonneg hr.le])
  refine ⟨Θ, hΘ, sign_eq_of_keepsSides hside fun s hs y hy => ?_, ?_⟩
  · have h5 := (hW' y hy).2.2.2
    show (1 - s) * y.2.2 + s * (G y).2.2 = 0 ↔ y.2.2 = 0
    rcases lt_trichotomy y.2.2 0 with h | h | h
    · rw [sign_neg h, sign_eq_neg_one_iff] at h5
      refine iff_of_false (fun h6 => ?_) h.ne
      linarith [convex_pos hs (neg_pos.2 h) (neg_pos.2 h5)]
    · rw [h, sign_zero, sign_eq_zero_iff] at h5
      simp [h, h5]
    · rw [sign_pos h, sign_eq_one_iff] at h5
      exact iff_of_false (convex_pos hs h h5).ne' h.ne'
  · filter_upwards [hΘG, hW.mem_nhdsSet.2 hKW] with x hx hxW
    obtain ⟨-, h5, h6, -⟩ := hW' x hxW
    rw [hx, hτ1, logPath, Complex.ofReal_one, one_mul, mul_exp_quotientLog h5 h6]
    simp

/-- **Change of the radius.**  Circles of the plane of different radii, with their neighbourhoods,
are carried to each other by an isotopy with support near the circles between them. -/
theorem exists_supportedFamily_scale {c : ℝ} {O : Set (ℂ × ℝ × ℝ)} (hO : IsOpen O)
    (hKO : ∀ s ∈ Icc (0 : ℝ) 1, sphere (0 : ℂ) (Real.exp (s * c)) ×ˢ {(0 : ℝ × ℝ)} ⊆ O) :
    ∃ Θ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t x, SignType.sign (Θ t x).2.2 = SignType.sign x.2.2) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ × ℝ)}), Θ 1 x = (Real.exp c • x.1, x.2) := by
  let L : ℝ → ℂ × ℝ × ℝ →L[ℝ] ℂ × ℝ × ℝ := fun s =>
    (Real.exp (s * c) • ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))
  have hL : ∀ s, Injective (L s) := by
    intro s x y hxy
    have h1 : (L s x).2 = (L s y).2 := congrArg Prod.snd hxy
    exact Prod.ext (smul_right_injective ℂ (Real.exp_ne_zero (s * c)) (congrArg Prod.fst hxy)) h1
  have hf : ContDiff ℝ ∞ (uncurry fun s x => L s x) := by
    refine ContDiff.prodMk ?_ contDiff_snd.snd
    exact (Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const)).smul contDiff_snd.fst
  obtain ⟨Θ, τ, hΘ, hside, -, -, -, hτ1, -, hΘL⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (V := ∅) (f := fun s x => L s x)
      ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_singleton (x := (0 : ℝ × ℝ)))) isOpen_univ
      (subset_univ _) hf.contDiffOn (fun y _ => by simp [L]) hO isOpen_empty
      (fun _ y hy => hy.1.elim) (fun s _ => (hL s).injOn)
      (fun s _ y _ => by
        rw [ContinuousLinearMap.fderiv]
        exact ⟨hL s, (LinearMap.injective_iff_surjective (f := (L s).toLinearMap)).1 (hL s)⟩)
      (fun s hs y hy => Or.inl (hKO s hs ⟨by
        rw [mem_sphere_zero_iff_norm]
        show ‖Real.exp (s * c) • y.1‖ = _
        rw [norm_smul, mem_sphere_zero_iff_norm.1 hy.1, mul_one, Real.norm_eq_abs, Real.abs_exp],
        hy.2⟩))
  refine ⟨Θ, hΘ, sign_eq_of_keepsSides hside fun _ _ _ _ => Iff.rfl, ?_⟩
  filter_upwards [hΘL] with x hx
  rw [hx, hτ1]
  show (Real.exp (1 * c) • x.1, x.2) = _
  rw [one_mul]

end FurtherNotions.RelativeHandlebody.HalfTube
