/-
The flow between gauge transforms by exponentials.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow

/-!
# The flow to gauge transforms by exponentials

Gauge transformations with a logarithm do not change the flow between pairs: the flow to the gauge
transform by `exp (i s f)` is proportional to `s`, and an integer.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.flow_gaugeField_exp`: the flow from a pair to its gauge
  transform.
* `FurtherProofs.MonopoleKnot.SliceDatum.functional_gaugeField_exp`: the functional.
* `FurtherProofs.MonopoleKnot.SliceDatum.flow_gaugeField_exp_gaugeField_exp`: the flow between
  gauge transforms.
-/

open scoped ComplexConjugate ContDiff
open Manifold MonopoleFloer Set

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
  {f g : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
include hx hf

/-- **There is no flow** from a pair to its gauge transform by an exponential. -/
theorem flow_gaugeField_exp : D.flow x (MonopoleFloer.gaugeField D.isLocalFrameOn D.field
    (fun y => Complex.exp (f y * Complex.I)) x) = 0 := by
  -- the flow to the gauge transform by `exp (i s f)` is proportional to `s`
  let C : ℝ := ∫ y, ∑ k, frameDeriv D.frame k f y *
    starCurvature D.isLocalFrameOn D.field 0 y k ∂frameVolume D.frame
  have hC (s : ℝ) : 2 * Real.pi ^ 2 * D.flow x (MonopoleFloer.gaugeField D.isLocalFrameOn D.field
      (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) x) = -(1 / 2 * (s * C)) := by
    have hg := exp_mem_gaugeGroup hf s
    have h1 (y k) : (conj (Complex.exp ((s * f y : ℝ) * Complex.I)) *
        frameDeriv D.frame k (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) y).im =
          s * frameDeriv D.frame k f y := by
      have h1 := congrFun (congrFun (congrArg Prod.fst
        (MonopoleKnot.gaugeField_exp (he := D.isLocalFrameOn) (u := D.field) hf x s)) y) k
      rw [← inv_eq_conj hg]
      exact mul_left_cancel₀ two_ne_zero (sub_right_injective h1)
    rw [flow_gaugeField hg hx, functional, functional,
      D.isTame.exists_gradient.choose_spec.1 _ hg x hx,
      chernSimonsDirac_gaugeField _ _ D.contMDiff_field D.field_ne_zero hg hx]
    simp only [h1, mul_assoc, ← Finset.mul_sum, MeasureTheory.integral_const_mul]
    ring
  have hC0 : C = 0 := by
    by_contra h0
    have h1 := hC (-(2 * Real.pi ^ 2 / C))
    rw [neg_mul, div_mul_cancel₀ _ h0, mul_neg, neg_neg, mul_comm (1 / 2)] at h1
    have h2 := mul_left_cancel₀ (by positivity) h1
    have h3 := (div_eq_iff two_ne_zero).1 h2.symm
    norm_cast at h3
    omega
  have h1 := hC 1
  rw [hC0, mul_zero, mul_zero, neg_zero, mul_eq_zero_iff_left (by positivity)] at h1
  simpa only [one_mul] using Int.cast_eq_zero.1 h1

/-- **The functional** of a gauge transform by an exponential. -/
theorem functional_gaugeField_exp : D.functional (MonopoleFloer.gaugeField D.isLocalFrameOn D.field
    (fun y => Complex.exp (f y * Complex.I)) x) = D.functional x := by
  have h := flow_gaugeField (D := D) (by simpa only [one_mul] using exp_mem_gaugeGroup hf 1 :
    (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup D.Slice) hx
  rw [flow_gaugeField_exp hx hf, Int.cast_zero, mul_zero] at h
  exact (sub_eq_zero.1 h.symm)

/-- **The flow between gauge transforms** by exponentials. -/
theorem flow_gaugeField_exp_gaugeField_exp (hy : IsSmoothField y)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) : D.flow
      (MonopoleFloer.gaugeField D.isLocalFrameOn D.field (fun y => Complex.exp (f y * Complex.I)) x)
      (MonopoleFloer.gaugeField D.isLocalFrameOn D.field (fun y => Complex.exp (g y * Complex.I)) y)
      = D.flow x y := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hs {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {f : D.Slice → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn
    (by simpa only [one_mul] using exp_mem_gaugeGroup hf 1 :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup D.Slice) hx
  have h1 := flow_add (D := D) hx (hs hx hf) (hs hy hg)
  have h2 := flow_add (D := D) hx hy (hs hy hg)
  rw [flow_gaugeField_exp hx hf] at h1
  rw [flow_gaugeField_exp hy hg] at h2
  omega

end FurtherProofs.MonopoleKnot.SliceDatum
