/-
Smooth angles of maps to the circle, and their periodic parts.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Angles on a space cut open

A smooth map of a normed space to the unit circle has a smooth angle. A function of `(t, v)` that
has the period `2πi` in `v` is a function of `(t, exp v)`, smooth off the line `exp v = 0`, and a
product with a function of the radius that vanishes near zero is then smooth everywhere.

## Main results

* `GaugeAnalysis.exists_contDiff_angle`: smooth angles.
* `GaugeAnalysis.contDiffAt_comp_log`: descending along the exponential.
* `GaugeAnalysis.exists_angle_cap`: filling in a map to the circle that turns once about a line.
-/

open Complex Filter Topology
open scoped ContDiff Real

noncomputable section

namespace GaugeAnalysis

/-- A smooth map of a normed space to the unit circle has a smooth angle. -/
theorem exists_contDiff_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (h1 : ∀ x, ‖u x‖ = 1) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, u x = Complex.exp (g x * Complex.I) := by
  let U : C(E, Circle) :=
    ⟨fun x => ⟨u x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hu.continuous.subtype_mk _⟩
  obtain ⟨F, hF⟩ := Bruschlinsky.isNull_of_contractibleSpace U
  have hval : ∀ x, u x = Complex.exp (F x * Complex.I) := fun x =>
    (congrArg Subtype.val (hF x)).trans (Circle.coe_exp _)
  refine ⟨F, contDiff_iff_contDiffAt.2 fun x₀ => ?_, hval⟩
  have hs : ∀ᶠ x in 𝓝 x₀, |F x - F x₀| < π :=
    (isOpen_lt (F.continuous.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using Real.pi_pos)
  have hd : ContDiffAt ℝ ∞
      (fun x => F x₀ + (Complex.log (u x * Complex.exp (-(F x₀ : ℂ) * Complex.I))).im) x₀ := by
    suffices h : ContDiffAt ℝ ∞
        (fun x => Complex.log (u x * Complex.exp (-(F x₀ : ℂ) * Complex.I))) x₀ from
      contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp x₀ h)
    refine ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ).comp x₀
      (hu.contDiffAt.mul contDiffAt_const)
    rw [hval, ← Complex.exp_add]
    simp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hs] with x hx
  obtain ⟨h2, h3⟩ := abs_lt.1 hx
  rw [hval, ← Complex.exp_add, show (F x : ℂ) * I + -(F x₀ : ℂ) * I = ((F x - F x₀ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.log_exp (by simpa using h2) (by simpa using h3.le)]
  simp

/-- A function with the period `2πi` in its second variable, read through the logarithm, is
smooth off the origin of that variable. -/
theorem contDiffAt_comp_log {H : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hp : ∀ t v, H (t, v + 2 * π * I) = H (t, v)) {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => H (p.1, Complex.log p.2)) q := by
  have hz : ∀ t v (k : ℤ), H (t, v + k * (2 * π * I)) = H (t, v) := fun t v k => by
    have h : Function.Periodic (fun s : ℝ => H (t, v + s * (2 * π * I))) 1 := fun s => by
      simp only [ofReal_add, ofReal_one, add_mul, one_mul, ← add_assoc, hp]
    simpa using h.int_mul k 0
  have hd : ContDiffAt ℝ ∞
      (fun p : ℝ × ℂ => H (p.1, Complex.log (p.2 / q.2) + Complex.log q.2)) q := by
    refine hH.contDiffAt.comp q (contDiffAt_fst.prodMk (ContDiffAt.add ?_ contDiffAt_const))
    exact ((Complex.contDiffAt_log (n := ∞) (by simp [hq])).restrict_scalars ℝ).comp q
      (contDiffAt_snd.div_const _)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_ne.mem_nhds hq)] with p hp0
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (Complex.log p.2) =
        Complex.exp (Complex.log (p.2 / q.2) + Complex.log q.2) by
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hp0 hq), Complex.exp_log hq,
        div_mul_cancel₀ _ hq, Complex.exp_log hp0])
  rw [hk, hz]

/-- **Capping an angle.** Let `g` be a smooth angle on `ℝ × ℂ`, read at the exponential of the
second variable, which grows by `2π` round the circle of radius one and by a multiple of `2π`
along the line. Some smooth function with the period `2π` along the line is zero exactly on it,
has onto differential there and is `exp (i g)` outside the tube of radius one. -/
theorem exists_angle_cap {g : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h₂ : ∀ t v, g (t, v + 2 * π * I) = g (t, v) + 2 * π) {m : ℤ}
    (h₁ : ∀ t v, g (t + 2 * π, v) = g (t, v) + m * (2 * π)) :
    ∃ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F ∧ (∀ t w, F (t + 2 * π, w) = F (t, w)) ∧
      (∀ p, F p = 0 ↔ p.2 = 0) ∧ (∀ t, Function.Surjective (fderiv ℝ F (t, 0))) ∧
      ∀ p, 1 ≤ ‖p.2‖ → F p = Complex.exp (g (p.1, Complex.log p.2) * I) := by
  let H : ℝ × ℂ → ℝ := fun p => g p - p.2.im - m * p.1
  have hH : ContDiff ℝ ∞ H :=
    (hg.sub (Complex.imCLM.contDiff.comp contDiff_snd)).sub (contDiff_const.mul contDiff_fst)
  have hH₂ : ∀ t v, H (t, v + 2 * π * I) = H (t, v) := fun t v => by
    simp only [H, h₂, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hH₁ : ∀ t v, H (t + 2 * π, v) = H (t, v) := fun t v => by
    simp only [H, h₁]
    ring
  let χ : ℝ × ℂ → ℝ := fun p => Real.smoothTransition (2 * ‖p.2‖ ^ 2 - 1)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hs).sub contDiff_const)
  have hprod : ContDiff ℝ ∞ fun p : ℝ × ℂ => χ p * H (p.1, Complex.log p.2) := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    rcases eq_or_ne q.2 0 with hq | hq
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hs.continuous.continuousAt.eventually
        (gt_mem_nhds (show ‖q.2‖ ^ 2 < (1 / 2 : ℝ) by simp [hq]))] with p hp
      simp [χ, Real.smoothTransition.zero_of_nonpos (show 2 * ‖p.2‖ ^ 2 - 1 ≤ 0 by linarith)]
    · exact hχ.contDiffAt.mul (contDiffAt_comp_log hH hH₂ hq)
  let D : ℝ × ℂ → ℝ := fun p => 1 - χ p + χ p * ‖p.2‖ ^ 2
  have hD : ∀ p, 0 < D p := fun p => by
    have h0 := Real.smoothTransition.nonneg (2 * ‖p.2‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (2 * ‖p.2‖ ^ 2 - 1)
    rcases le_or_gt (2 * ‖p.2‖ ^ 2 - 1) 0 with h | h
    · simp [D, χ, Real.smoothTransition.zero_of_nonpos h]
    · show 0 < 1 - χ p + χ p * ‖p.2‖ ^ 2
      simp only [χ]
      nlinarith
  let A : ℝ × ℂ → ℂ := fun p =>
    ((Real.sqrt (D p))⁻¹ : ℝ) * Complex.exp ((m * p.1 + χ p * H (p.1, Complex.log p.2) : ℝ) * I)
  have hA : ContDiff ℝ ∞ A := by
    refine (Complex.ofRealCLM.contDiff.comp (ContDiff.inv ?_
      fun p => (Real.sqrt_pos.2 (hD p)).ne')).mul ?_
    · exact ((contDiff_const.sub hχ).add (hχ.mul hs)).sqrt fun p => (hD p).ne'
    · exact ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_fst).add hprod)).mul contDiff_const).cexp
  have hA0 : ∀ p, A p ≠ 0 := fun p =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hD p)).ne'))
      (Complex.exp_ne_zero _)
  refine ⟨fun p => p.2 * A p, contDiff_snd.mul hA, fun t w => ?_, fun p => ?_, fun t => ?_,
    fun p hp => ?_⟩
  · simp only [A, χ, D, hH₁]
    rw [show ((m * (t + 2 * π) + Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) *
        H (t, Complex.log w) : ℝ) : ℂ) * I =
      ((m * t + Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) * H (t, Complex.log w) : ℝ) : ℂ) * I +
        m * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [hA0 p]
  · have hd : HasFDerivAt (fun p : ℝ × ℂ => p.2 * A p)
        ((0 : ℂ) • fderiv ℝ A (t, 0) + A (t, 0) • ContinuousLinearMap.snd ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_snd.mul ((hA.differentiable (by simp)) (t, 0)).hasFDerivAt
    intro z
    refine ⟨(0, z / A (t, 0)), ?_⟩
    rw [hd.fderiv]
    simp [mul_div_cancel₀ z (hA0 (t, 0))]
  · have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hp; linarith
    have hχ1 : χ p = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    simp only [A, D, hχ1, sub_self, zero_add, one_mul, H, Complex.log_im,
      Real.sqrt_sq (norm_nonneg p.2)]
    rw [show (m : ℝ) * p.1 + (g (p.1, Complex.log p.2) - p.2.arg - m * p.1) =
      g (p.1, Complex.log p.2) - p.2.arg by ring]
    conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I p.2]
    rw [mul_mul_mul_comm, ← Complex.exp_add, Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp0)), one_mul]
    congr 1
    push_cast
    ring

end GaugeAnalysis
