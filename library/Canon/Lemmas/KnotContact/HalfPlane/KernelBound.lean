/-
Integrals of the Cauchy kernel against weights in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weights against the Cauchy kernel

* `KnotContact.integrable_weight_div`: `(1 + |y|) ^ (-p) / |z - y|` is integrable for `p > 1`.
* `KnotContact.exists_weight_bound`: for `1 < p < 2` its integral is at most a multiple of
  `|z| ^ (1 - p)`.
-/

open MeasureTheory Set Metric

noncomputable section

namespace KnotContact

/-- For `1 < p` the weight over the kernel is integrable. -/
theorem integrable_weight_div {p : ℝ} (hp : 1 < p) (z : ℂ) :
    Integrable fun y : ℂ => (1 + ‖y‖) ^ (-p) / ‖z - y‖ := by
  have hm : AEStronglyMeasurable (fun y : ℂ => (1 + ‖y‖) ^ (-p) / ‖z - y‖) volume :=
    ((measurable_const.add measurable_norm).pow_const _ |>.div
      (measurable_id.const_sub z).norm).aestronglyMeasurable
  have h1 : LocallyIntegrable fun u : ℂ => u⁻¹ := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; norm_num) (ae_of_all _ fun u => ?_)
      measurable_inv.aestronglyMeasurable
    simp [Real.rpow_neg_one]
  have hnear : IntegrableOn (fun y : ℂ => (1 + ‖y‖) ^ (-p) / ‖z - y‖) (closedBall z 1) := by
    have hi : Integrable ((closedBall (0 : ℂ) 1).indicator fun u : ℂ => ‖u⁻¹‖) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (h1.integrableOn_isCompact (isCompact_closedBall 0 1)).norm
    refine ((hi.comp_sub_right z).integrableOn).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 hy), Real.norm_of_nonneg (by positivity),
      norm_inv, div_eq_mul_inv, norm_sub_rev z y]
    refine mul_le_of_le_one_left (by positivity) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
  have hfar : IntegrableOn (fun y : ℂ => (1 + ‖y‖) ^ (-p) / ‖z - y‖) (closedBall z 1)ᶜ := by
    have hw : Integrable fun y : ℂ => (‖z‖ + 2) * (1 + ‖y‖) ^ (-(p + 1)) :=
      (integrable_one_add_norm (r := p + 1) (by rw [Complex.finrank_real_complex]; push_cast; linarith)).const_mul _
    refine hw.integrableOn.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
    rw [Real.norm_of_nonneg (by positivity), neg_add, Real.rpow_add (by positivity),
      Real.rpow_neg_one, ← mul_assoc, div_eq_mul_inv, mul_comm (‖z‖ + 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by linarith), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith [norm_le_norm_add_norm_sub' y z, norm_sub_rev y z, norm_nonneg z]
  simpa using hnear.union hfar

/-- The scale invariant weight over the kernel at `1`. -/
theorem integrable_rpow_div_one_sub {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    Integrable fun y : ℂ => ‖y‖ ^ (-p) / ‖1 - y‖ := by
  have hm : AEStronglyMeasurable (fun y : ℂ => ‖y‖ ^ (-p) / ‖1 - y‖) volume :=
    ((measurable_norm.pow_const _).div (measurable_id.const_sub 1).norm).aestronglyMeasurable
  have hnear : IntegrableOn (fun y : ℂ => ‖y‖ ^ (-p) / ‖1 - y‖) (closedBall 0 (1 / 2)) := by
    have h1 : LocallyIntegrable fun u : ℂ => 2 * ‖u‖ ^ (-p) :=
      locallyIntegrable_of_norm_le_rpow (C := 2) (α := p)
        (by rw [Complex.finrank_real_complex]; norm_num)
        (by rw [Complex.finrank_real_complex]; push_cast; linarith)
        (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (by positivity)])
        ((measurable_norm.pow_const _).const_mul 2).aestronglyMeasurable
    refine (h1.integrableOn_isCompact (isCompact_closedBall 0 (1 / 2))).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [mem_closedBall_zero_iff] at hy
    have : 1 / 2 ≤ ‖1 - y‖ := by
      have := norm_sub_norm_le (1 : ℂ) y
      rw [norm_one] at this
      linarith
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) this) (by positivity)
  have hfar : IntegrableOn (fun y : ℂ => ‖y‖ ^ (-p) / ‖1 - y‖) (closedBall 0 (1 / 2))ᶜ := by
    have hw := (integrable_weight_div hp (1 : ℂ)).const_mul (3 ^ p : ℝ)
    refine hw.integrableOn.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      ← Real.inv_rpow (norm_nonneg _), ← Real.div_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [inv_le_iff_one_le_mul₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  simpa using hnear.union hfar

/-- The integral of the weight over the kernel is at most a multiple of `|z| ^ (1 - p)`. -/
theorem exists_weight_bound {p : ℝ} (hp : 1 < p) (hp' : p < 2) :
    ∃ K : ℝ, ∀ z : ℂ, z ≠ 0 →
      ∫ y : ℂ, (1 + ‖y‖) ^ (-p) / ‖z - y‖ ≤ K * ‖z‖ ^ (1 - p) := by
  refine ⟨∫ y : ℂ, ‖y‖ ^ (-p) / ‖1 - y‖, fun z hz => ?_⟩
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz
  let u : Circle := ⟨z / (r : ℂ), by simp [Submonoid.unitSphere, hr, hz]⟩
  have hu : (r : ℂ) * (u : ℂ) = z := by
    show (r : ℂ) * (z / (r : ℂ)) = z
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    field_simp
  set φ : ℂ → ℝ := fun y => ‖y‖ ^ (-p) / ‖z - y‖ with hφ
  have hsc : ∀ y : ℂ, φ (r • rotation u y) = r ^ (-p - 1) * (‖y‖ ^ (-p) / ‖1 - y‖) := by
    intro y
    have h1 : ‖r • rotation u y‖ = r * ‖y‖ := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr0.le]
    have h2 : z - r • rotation u y = z * (1 - y) := by
      rw [Complex.real_smul, rotation_apply, ← mul_assoc, hu]
      ring
    rw [hφ]
    dsimp only
    rw [h1, h2, norm_mul, ← hr, Real.mul_rpow hr0.le (norm_nonneg _), Real.rpow_sub_one hr0.ne']
    field_simp
  have e0 := (integrable_comp_smul_iff (μ := volume) φ hr0.ne').1
  have hrot := (rotation u).measurePreserving
  have hi : Integrable φ := by
    refine e0 ?_
    refine (hrot.integrable_comp_emb (rotation u).toHomeomorph.measurableEmbedding).1 ?_
    exact ((integrable_rpow_div_one_sub hp hp').const_mul (r ^ (-p - 1))).congr
      (ae_of_all _ fun y => (hsc y).symm)
  have e1 : ∫ y, φ (r • y) = r ^ (-p - 1) * ∫ y : ℂ, ‖y‖ ^ (-p) / ‖1 - y‖ := by
    rw [← hrot.integral_comp (rotation u).toHomeomorph.measurableEmbedding (fun y => φ (r • y))]
    simp only [hsc, integral_const_mul]
  rw [Measure.integral_comp_smul, Complex.finrank_real_complex, smul_eq_mul,
    abs_of_nonneg (by positivity)] at e1
  calc ∫ y : ℂ, (1 + ‖y‖) ^ (-p) / ‖z - y‖ ≤ ∫ y, φ y := by
        refine integral_mono_ae (integrable_weight_div hp z) hi ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with y hy
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hy) (by linarith) (by linarith)
    _ = r ^ 2 * (r ^ (-p - 1) * ∫ y : ℂ, ‖y‖ ^ (-p) / ‖1 - y‖) := by
        rw [← e1]; field_simp
    _ = _ := by
        rw [← mul_assoc, mul_comm _ (r ^ (1 - p)), ← Real.rpow_natCast r 2,
          ← Real.rpow_add hr0]
        rw [show ((2 : ℕ) : ℝ) + (-p - 1) = 1 - p by push_cast; ring]

end KnotContact

end
