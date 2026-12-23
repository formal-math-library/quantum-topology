/-
A tube twisted along its core away from the angle zero.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Twisted tubes

A tube of a link is twisted `n` times by turning its discs by `n` times a smooth angle that makes
one turn along the core and vanishes near the angle zero, so that the tube is unchanged there.

## Main definitions

* `FloerTheory.NegativeDefinite.Trace.lateAngle`: the angle.
* `FloerTheory.NegativeDefinite.Trace.twist`: the twisted tube.

## Main results

* `FloerTheory.NegativeDefinite.Trace.twist_apply_of_abs_le`: the twisted tube near the angle zero.
* `FloerTheory.NegativeDefinite.Trace.preservesOrientation_twist`: its orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Real

noncomputable section

namespace FloerTheory.NegativeDefinite.Trace

/-- An angle which makes one turn in each period and vanishes near zero. -/
def lateAngle (t : ℝ) : ℝ :=
  t - smoothTransition (4 * cos t - 2) * arcsin (sin t)

/-- The angle makes one turn in each period. -/
theorem lateAngle_add_two_pi (t : ℝ) : lateAngle (t + 2 * π) = lateAngle t + 2 * π := by
  simp only [lateAngle, cos_add_two_pi, sin_add_two_pi]
  ring

/-- The angle vanishes near zero. -/
theorem lateAngle_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) : lateAngle t = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have hc : 7 / 8 ≤ cos t := by
    nlinarith [one_sub_sq_div_two_le_cos (x := t)]
  rw [lateAngle, smoothTransition.one_of_one_le (by linarith), one_mul,
    arcsin_sin (by linarith [pi_gt_three]) (by linarith [pi_gt_three]), sub_self]

/-- The angle is smooth. -/
theorem contDiff_lateAngle : ContDiff ℝ ∞ lateAngle := by
  refine contDiff_id.sub (contDiff_iff_contDiffAt.2 fun t => ?_)
  rcases lt_or_ge (cos t) (1 / 2) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_cos.continuousAt.eventually (eventually_lt_nhds h)] with s hs
    rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have hs : sin t ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq t]
    have h₁ : sin t ≠ -1 := fun e => by rw [e] at hs; norm_num at hs
    have h₂ : sin t ≠ 1 := fun e => by rw [e] at hs; norm_num at hs
    exact ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_cos).sub contDiff_const)).contDiffAt).mul
      ((contDiffAt_arcsin h₁ h₂).comp t contDiff_sin.contDiffAt)

/-- The discs of the product turned `n` times. -/
def turnDiscs (n : ℤ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Complex.exp (((n * lateAngle p.1 : ℝ) : ℂ) * Complex.I) * p.2)

/-- Turning the discs is smooth. -/
theorem contDiff_turnDiscs (n : ℤ) : ContDiff ℝ ∞ (turnDiscs n) :=
  contDiff_fst.prodMk (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_lateAngle.comp contDiff_fst))).mul contDiff_const).cexp.mul
      contDiff_snd)

/-- Turning the discs back undoes it. -/
theorem turnDiscs_neg (n : ℤ) (p : ℝ × ℂ) : turnDiscs (-n) (turnDiscs n p) = p := by
  refine Prod.ext rfl ?_
  show Complex.exp _ * (Complex.exp _ * p.2) = p.2
  rw [← mul_assoc, ← Complex.exp_add]
  simp [turnDiscs]

/-- The differential of turning the discs is injective. -/
theorem injective_fderiv_turnDiscs (n : ℤ) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (turnDiscs n) p) := by
  refine LeftInverse.injective (g := fderiv ℝ (turnDiscs (-n)) (turnDiscs n p)) fun v => ?_
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp p ((contDiff_turnDiscs (-n)).differentiable (by simp) _)
      ((contDiff_turnDiscs n).differentiable (by simp) _),
    show turnDiscs (-n) ∘ turnDiscs n = id from funext (turnDiscs_neg n), fderiv_id]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {c : ℕ}
  {L : Knot.Link (𝓡 3) M c}

/-- The tube twisted `n` times away from the angle zero. -/
def twist (T : Knot.Tube L) (n : ℤ) : Knot.Tube L where
  toFun i p := T i (turnDiscs n p)
  contMDiff' i := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p : ℝ × ℂ => T i (turnDiscs n p) :=
      (T.contMDiff_self i).comp (contDiff_turnDiscs n).contMDiff
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  periodic' i t w := by
    have h : Complex.exp (((n * lateAngle (t + 2 * π) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((n * lateAngle t : ℝ) : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by rw [lateAngle_add_two_pi]; push_cast; ring⟩
    simp only [turnDiscs]
    rw [h]
    exact T.periodic i t _
  mfderiv_injective' i p := by
    have h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ turnDiscs n) p) := by
      rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
        (((contDiff_turnDiscs n).differentiable (by simp)) p).mdifferentiableAt,
        mfderiv_eq_fderiv]
      exact (T.mfderiv_self_injective i _).comp (injective_fderiv_turnDiscs n p)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, k, hk⟩ := T.injective h
    refine ⟨hij, mul_left_cancel₀ (Complex.exp_ne_zero _) (hw.trans ?_), k, hk⟩
    show Complex.exp _ * w' = Complex.exp _ * w'
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(n * k), ?_⟩
    have ht : lateAngle t = lateAngle s - k * (2 * π) := by
      have hp : Function.Periodic (fun u => lateAngle u - u) (2 * π) := fun u => by
        simp [lateAngle_add_two_pi]
      have := hp.int_mul k t
      rw [show t + k * (2 * π) = s from by
        have : s - t = k * (2 * π) := hk
        linarith] at this
      linarith [show lateAngle s - s = lateAngle t - t from this,
        show s - t = k * (2 * π) from hk]
    dsimp only
    rw [ht]
    push_cast
    ring
  core' i t := by
    simp only [turnDiscs, mul_zero]
    exact T.core i t

/-- Near the angle zero nothing is changed. -/
theorem twist_apply_of_abs_le (T : Knot.Tube L) (n : ℤ) (i : Fin c) {t : ℝ} (ht : |t| ≤ 1 / 2)
    (w : ℂ) : twist T n i (t, w) = T i (t, w) := by
  show T i (turnDiscs n (t, w)) = _
  simp [turnDiscs, lateAngle_of_abs_le ht]

/-- The twisted tube keeps the orientation. -/
theorem preservesOrientation_twist [IsManifold (𝓡 3) ∞ M] {T : Knot.Tube L}
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) (n : ℤ) :
    (twist T n).PreservesOrientation o := by
  refine ((twist T n).preservesOrientation_iff_forall_exists o).2 fun i => ⟨0, ?_⟩
  refine (hT i 0).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt (x := (0 : ℝ × ℂ))).eventually
    (Metric.closedBall_mem_nhds (0 : ℝ) (ε := 1 / 2) (by norm_num))] with p hp
  exact (twist_apply_of_abs_le T n i (by simpa using hp) p.2).symm

end FloerTheory.NegativeDefinite.Trace

end
