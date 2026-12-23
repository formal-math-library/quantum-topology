/-
Maps to the circle that turn with a free action of the circle.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Maps to the circle that turn with an action

A map from a 3-manifold to the circle, of degree one along the orbits of a free action of the
circle, becomes equivariant when it is turned by a mean of its angle over the orbits.

## Main definitions

* `InstantonKnot.angularSpeed u`: the speed of a curve in the circle.

## Main results

* `InstantonKnot.eq_mul_exp_integral`: a curve in the circle is determined by its speed.
* `InstantonKnot.IsFreeCircleAction.exists_isCircleMap`: the equivariant map.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Real
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The speed of a curve in the circle. -/
def angularSpeed (u : ℝ → ℂ) (t : ℝ) : ℝ := (conj (u t) * deriv u t).im

variable {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (h1 : ∀ t, ‖u t‖ = 1)
include hu

theorem continuous_angularSpeed : Continuous (angularSpeed u) :=
  Complex.continuous_im.comp ((Complex.continuous_conj.comp hu.continuous).mul
    (hu.continuous_deriv (by simp)))

include h1

/-- The derivative of a curve in the circle. -/
theorem hasDerivAt_angularSpeed (t : ℝ) : HasDerivAt u (angularSpeed u t * Complex.I * u t) t := by
  have hd := (hu.differentiable (by simp) t).hasDerivAt
  have h2 : conj (u t) * u t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  have h3 : (conj (u t) * deriv u t).re = 0 := by
    have h4 := hd.norm_sq
    rw [show (fun t => ‖u t‖ ^ 2) = fun _ => (1 : ℝ) from funext fun t => by rw [h1, one_pow]] at h4
    have h5 := h4.unique (hasDerivAt_const t 1)
    rw [Complex.inner, mul_comm (deriv u t)] at h5
    linarith
  have h4 : conj (u t) * deriv u t = angularSpeed u t * Complex.I := by
    refine Complex.ext ?_ ?_
    · simp [h3]
    · simp [angularSpeed]
  refine hd.congr_deriv ?_
  rw [← h4]
  linear_combination -deriv u t * h2

/-- A curve in the circle is determined by its speed. -/
theorem eq_mul_exp_integral (s t : ℝ) :
    u t = u s * Complex.exp ((∫ r in s..t, angularSpeed u r : ℝ) * Complex.I) := by
  have hd (t : ℝ) : HasDerivAt (fun t =>
      u t * Complex.exp (-((∫ r in s..t, angularSpeed u r : ℝ) * Complex.I))) 0 t := by
    have h2 := ((continuous_angularSpeed hu).integral_hasStrictDerivAt s t).hasDerivAt
    refine ((hasDerivAt_angularSpeed hu h1 t).mul
      ((h2.ofReal_comp.mul_const Complex.I).neg.cexp)).congr_deriv ?_
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t s
  simp only [intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

omit hu h1

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A free action of the circle is smooth. -/
theorem IsFreeCircleAction.contMDiff {act : Circle → Y → Y} (h : IsFreeCircleAction act univ) :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × Y => act p.1 p.2 :=
  contMDiffOn_univ.1 (univ_prod_univ ▸ h.contMDiffOn)

variable [IsManifold (𝓡 3) ∞ Y]

/-- **A map to the circle of degree one along the orbits** of a free action of the circle is in the
class of one that turns with the action. -/
theorem IsFreeCircleAction.exists_isCircleMap {act : Circle → Y → Y}
    (hact : IsFreeCircleAction act univ) {f : Y → ℂ} (hf : IsCircleMap f)
    (h : ∀ y, SameClassOn univ (fun c : Circle => f y * c) fun c => f (act c y)) :
    ∃ θ, IsCircleMap θ ∧ SameClassOn univ f θ ∧ ∀ (c : Circle) y, θ (act c y) = c * θ y := by
  let u (y : Y) (t : ℝ) : ℂ := f (act (Circle.exp t) y)
  have hus : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => u p.2 p.1 :=
    hf.contMDiff.comp (hact.contMDiff.comp
      ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd))
  have hu (y : Y) : ContDiff ℝ ∞ (u y) :=
    (hus.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff
  have hu1 (y : Y) (t : ℝ) : ‖u y t‖ = 1 := hf.norm_eq_one _
  have hu0 (y : Y) : u y 0 = f y := by
    simp only [u, Circle.exp_zero]
    rw [hact.one y trivial]
  have hshift (y : Y) (s t : ℝ) : u (act (Circle.exp s) y) t = u y (t + s) := by
    simp only [u]
    rw [Circle.exp_add, hact.mul _ _ y trivial]
  let P (y : Y) (t : ℝ) : ℝ := ∫ r in 0..t, angularSpeed (u y) r
  have hPd (y : Y) (t : ℝ) : HasDerivAt (P y) (angularSpeed (u y) t) t :=
    ((continuous_angularSpeed (hu y)).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hP (y : Y) : P y (2 * π) = 2 * π := by
    obtain ⟨k, hk, hk'⟩ := h y
    have h2 (t : ℝ) : ∃ n : ℤ, P y t - t - k (Circle.exp t) = n * (2 * π) := by
      have h3 := eq_mul_exp_integral (hu y) (hu1 y) 0 t
      rw [hu0] at h3
      have h4 := (hk' (Circle.exp t) trivial).symm.trans h3
      have h5 : f y ≠ 0 := norm_ne_zero_iff.1 ((hf.norm_eq_one y).symm ▸ one_ne_zero)
      rw [mul_assoc, mul_right_inj' h5, Circle.coe_exp, ← Complex.exp_add,
        Complex.exp_eq_exp_iff_exists_int] at h4
      obtain ⟨n, hn⟩ := h4
      refine ⟨-n, ?_⟩
      have h6 : t + k (Circle.exp t) = P y t + n * (2 * π) := by
        have h7 : ((t + k (Circle.exp t) : ℝ) : ℂ) * Complex.I =
            ((P y t + n * (2 * π) : ℝ) : ℂ) * Complex.I := by
          push_cast
          linear_combination hn
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h7
      push_cast
      linarith
    choose n hn using h2
    have h3 : Continuous n := by
      refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
      have h4 : (Int.cast ∘ n : ℝ → ℝ) = fun t => (P y t - t - k (Circle.exp t)) / (2 * π) :=
        funext fun t => by rw [hn, mul_div_cancel_right₀ _ two_pi_pos.ne']; rfl
      rw [h4]
      exact (((continuous_iff_continuousAt.2 fun t => (hPd y t).continuousAt).sub continuous_id).sub
        ((continuousOn_univ.1 hk).comp Circle.exp.continuous)).div_const _
    have h4 := PreconnectedSpace.constant (α := ℝ) inferInstance h3 (x := 2 * π) (y := 0)
    have h5 := hn (2 * π)
    have h6 := hn 0
    rw [h4, ← h6, Circle.exp_two_pi, Circle.exp_zero] at h5
    have h7 : P y 0 = 0 := intervalIntegral.integral_same
    linarith
  let m (y : Y) : ℝ := (2 * π)⁻¹ * ∫ t in 0..2 * π, (2 * π - t) * angularSpeed (u y) t
  have hm : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ m := by
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × Y => (2 * π - p.1) * angularSpeed (u p.2) p.1 :=
      (contMDiff_const.sub contMDiff_fst).mul (Complex.imCLM.contDiff.comp_contMDiff
        ((contDiff_fst.mul contDiff_snd).comp_contMDiff
          ((Complex.conjCLE.contDiff.comp_contMDiff hus).prodMk_space
            (MonopoleFloer.contMDiff_deriv_family (F := fun t y => u y t) hus))))
    refine contMDiff_const.mul fun y => ?_
    have h2 := ParametricInterval.contDiffOn_integral (a := 0) (b := 2 * π)
      (isOpen_extChartAt_target (I := 𝓡 3) y)
      (f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (2 * π - q.2) * angularSpeed (u ((extChartAt (𝓡 3) y).symm q.1)) q.2)
      (contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn
        (contDiff_snd.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm y).comp
          contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1))))
    refine ((h2.contMDiffOn.contMDiffAt (extChartAt_target_mem_nhds y)).comp y
      contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) y] with z hz
    simp only [Function.comp_apply, (extChartAt (𝓡 3) y).left_inv hz]
  have hturn (y : Y) (s t : ℝ) :
      angularSpeed (u (act (Circle.exp s) y)) t = angularSpeed (u y) (t + s) := by
    rw [angularSpeed, angularSpeed, hshift, funext (hshift y s), deriv_comp_add_const]
  have hPc (y : Y) : Continuous (P y) :=
    continuous_iff_continuousAt.2 fun t => (hPd y t).continuousAt
  have hper (y : Y) : Function.Periodic (fun t => P y t - t) (2 * π) := fun t => by
    have h2 := hP (act (Circle.exp t) y)
    simp only [P, hturn] at h2
    rw [intervalIntegral.integral_comp_add_right (angularSpeed (u y)), zero_add, add_comm (2 * π),
      ← intervalIntegral.integral_interval_sub_left
        ((continuous_angularSpeed (hu y)).intervalIntegrable 0 (t + 2 * π))
        ((continuous_angularSpeed (hu y)).intervalIntegrable 0 t)] at h2
    change P y (t + 2 * π) - (t + 2 * π) = P y t - t
    linarith
  have hM (y : Y) (s : ℝ) : ∫ t in 0..2 * π, (2 * π - t) * angularSpeed (u y) (t + s) =
      (∫ t in 0..2 * π, P y t - t) + 2 * π * π + 2 * π * (s - P y s) := by
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
      (u := fun t => 2 * π - t) (u' := fun _ => -1) (v := fun t => P y (t + s) - P y s)
      (v' := fun t => angularSpeed (u y) (t + s))
      (fun t _ => (hasDerivAt_id t).const_sub (2 * π))
      (fun t _ => ((hPd y (t + s)).comp_add_const t s).sub_const _)
      (continuous_const.intervalIntegrable _ _)
      (((continuous_angularSpeed (hu y)).comp
        (continuous_id.add continuous_const)).intervalIntegrable _ _)
    have h3 : ∫ t in 0..2 * π, P y (t + s) - (t + s) = ∫ t in 0..2 * π, P y t - t := by
      rw [intervalIntegral.integral_comp_add_right (fun t => P y t - t), zero_add, add_comm (2 * π),
        (hper y).intervalIntegral_add_eq s 0, zero_add]
    have h4 : ∫ t in 0..2 * π, P y (t + s) - P y s = (∫ t in 0..2 * π, P y (t + s) - (t + s)) +
        ∫ t in 0..2 * π, t + (s - P y s) := by
      rw [← intervalIntegral.integral_add]
      · exact intervalIntegral.integral_congr fun t _ => by ring
      · exact (((hPc y).comp (continuous_id.add continuous_const)).sub
          (continuous_id.add continuous_const)).intervalIntegrable _ _
      · exact (continuous_id.add continuous_const).intervalIntegrable _ _
    rw [h2]
    simp only [sub_self, zero_mul, zero_add, mul_zero, neg_one_mul, intervalIntegral.integral_neg,
      sub_neg_eq_add]
    rw [h4, h3, intervalIntegral.integral_add (f := fun t => t)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), integral_id,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hmP (y : Y) (s : ℝ) : m (act (Circle.exp s) y) = m y + s - P y s := by
    have h3 := hM y 0
    simp only [add_zero] at h3
    have h7 : P y 0 = 0 := intervalIntegral.integral_same
    simp only [m, hturn]
    rw [hM, h3, h7]
    field_simp
    ring
  refine ⟨fun y => f y * Complex.exp (m y * Complex.I), hf.mul (.exp hm),
    ⟨m, hm.continuous.continuousOn, fun _ _ => rfl⟩, fun c y => ?_⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective c
  have h2 := eq_mul_exp_integral (hu y) (hu1 y) 0 s
  change u y s * Complex.exp (m (act (Circle.exp s) y) * Complex.I) = _
  rw [h2, hu0, hmP, mul_assoc, ← Complex.exp_add, Circle.coe_exp, mul_left_comm, ← Complex.exp_add]
  simp only [P]
  push_cast
  ring_nf

end FurtherProofs.InstantonKnot
