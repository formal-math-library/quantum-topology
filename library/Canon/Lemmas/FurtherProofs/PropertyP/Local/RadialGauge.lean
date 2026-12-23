/-
The radial gauge of a connection form on a ball, and its bound by the curvature.
-/
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Quaternion

/-!
# The radial gauge

A one-form on a ball about the origin with values in the imaginary quaternions has a gauge in which
it vanishes on the radial vectors.  In this gauge its value on a vector is bounded by the curvature
on the radial vector and this vector, so it is small on small balls.

## Main results

* `FurtherProofs.PropertyP.Local.norm_apply_le_of_radial`: forms which vanish on the radial
  vectors.
* `FurtherProofs.PropertyP.Local.exists_radialGauge`: the radial gauge.
-/

open scoped ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.PropertyP.Local

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {a : E → E →L[ℝ] 𝔸} {R C : ℝ} {x v : E}

/-- **A one-form which vanishes on the radial vectors** is bounded by its curvature. -/
theorem norm_apply_le_of_radial (ha : ∀ y ∈ ball (0 : E) R, DifferentiableAt ℝ a y)
    (hr : ∀ y ∈ ball (0 : E) R, a y y = 0) (hx : x ∈ ball (0 : E) R)
    (hC : ∀ y ∈ ball (0 : E) R, ‖formCurvature a y x v‖ ≤ C) : ‖a x v‖ ≤ C := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => t • a (t • x) v)
      (t • formCurvature a (t • x) x v) t := by
    have hy := Gauge.RadialGauge.smul_mem_ball hx ht
    have h1 : HasFDerivAt (fun y => a y v) ((fderiv ℝ a (t • x)).flip v) (t • x) := by
      simpa using (ha _ hy).hasFDerivAt.clm_apply (hasFDerivAt_const v (t • x))
    have h2 : fderiv ℝ a (t • x) v (t • x) + a (t • x) v = 0 := by
      have h3 := ((ha _ hy).hasFDerivAt.clm_apply (hasFDerivAt_id (t • x))).unique
        ((hasFDerivAt_const (0 : 𝔸) (t • x)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hr))
      simpa [add_comm] using DFunLike.congr_fun h3 v
    have h3 : t • a (t • x) x = 0 := by rw [← map_smul, hr _ hy]
    refine ((hasDerivAt_id t).smul
      (h1.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x))).congr_deriv ?_
    rw [map_smul] at h2
    have h4 : t • ⁅a (t • x) x, a (t • x) v⁆ = 0 := by
      rw [Ring.lie_def, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, h3, zero_mul, mul_zero,
        sub_zero]
    rw [formCurvature, smul_add, smul_sub, h4, add_zero, sub_eq_add_neg,
      neg_eq_of_add_eq_zero_right h2]
    simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := C)
    (fun t ht => (hd t ht).hasDerivWithinAt) fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans
        (hC _ (Gauge.RadialGauge.smul_mem_ball hx (Ico_subset_Icc_self ht)))
  simpa using h

end Radial

/-- **The radial gauge** of a one-form with values in the imaginary quaternions. -/
theorem exists_radialGauge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E → E →L[ℝ] ℍ[ℝ]} {R : ℝ} (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hre : ∀ y ∈ ball (0 : E) R, ∀ v, (A y v).re = 0) :
    ∃ u : E → ℍ[ℝ], ContDiffOn ℝ ∞ u (ball 0 R) ∧ (∀ y ∈ ball (0 : E) R, ‖u y‖ = 1) ∧
      ∀ x ∈ ball (0 : E) R, ∀ (v : E) (C : ℝ),
        (∀ y ∈ ball (0 : E) R, ‖formCurvature A y x v‖ ≤ C) → ‖gaugeForm u A x v‖ ≤ C := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  obtain ⟨u, hu, huu, hur⟩ := Gauge.RadialGauge.exists_unitary_radial hA fun y hy v =>
    Quaternion.star_eq_neg.2 (hre y hy v)
  have hu1 (y : E) (hy : y ∈ ball (0 : E) R) : ‖u y‖ = 1 := CStarRing.norm_of_mem_unitary (huu y hy)
  have hu0 (y : E) (hy : y ∈ ball (0 : E) R) : u y ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 y hy])
  have hud (y : E) (hy : y ∈ ball (0 : E) R) : ContDiffAt ℝ 2 u y :=
    (hu.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hAd (y : E) (hy : y ∈ ball (0 : E) R) : ContDiffAt ℝ 1 A y :=
    (hA.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  refine ⟨u, hu, hu1, fun x hx v C hC => norm_apply_le_of_radial (fun y hy =>
    (contDiffAt_gaugeForm (hud y hy) (hu0 y hy) (hAd y hy)).differentiableAt one_ne_zero)
    (fun y hy => ?_) hx fun y hy => ?_⟩
  · rw [gaugeForm_apply, ← eq_inv_of_mul_eq_one_left (Unitary.mem_iff.1 (huu y hy)).1]
    exact (hur y hy).2
  · rw [formCurvature_gaugeForm (hud y hy) (hu0 y hy) (hAd y hy), norm_mul, norm_mul, norm_inv,
      hu1 y hy, inv_one, one_mul, mul_one]
    exact hC y hy

end FurtherProofs.PropertyP.Local
