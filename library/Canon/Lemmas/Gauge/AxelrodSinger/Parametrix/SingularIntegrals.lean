/-
Integrals against a kernel with an inverse square singularity on three-space.
-/
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Inverse square singularities in three-space

The function `‖x - y‖ ^ (-2)` is integrable near `y` in three-space, so a kernel continuous off
`y` and of that size near `y` can be integrated against continuous functions with compact support.

## Main results

* `Gauge.AxelrodSinger.Parametrix.integrableOn_norm_zpow`: integrability on balls.
* `Gauge.AxelrodSinger.Parametrix.integrable_comp_of_singular`: integrability of the product.
-/

open Set Filter MeasureTheory Metric
open scoped Topology

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

/-- The inverse square of the norm is integrable on balls of three-space. -/
theorem integrableOn_norm_zpow (r : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖ ^ (-2 : ℤ)) (ball 0 r) := by
  rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (f :=
      fun t : ℝ => t ^ (-2 : ℤ)),
    finrank_euclideanSpace_fin]
  refine ((integrableOn_const (s := Ioo (0 : ℝ) r) (C := (1 : ℝ))
    (by simp [Real.volume_Ioo])).congr_fun (fun t ht => ?_) measurableSet_Ioo)
  have ht0 : t ≠ 0 := ht.1.ne'
  simp only [show (3 : ℕ) - 1 = 2 from rfl, smul_eq_mul]
  field_simp

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- A kernel continuous off `y` in `U` that is at most `C ‖x - y‖ ^ (-2)` near `y` gives an
integrable product with a continuous function with compact support in `U`. -/
theorem integrable_comp_of_singular {U : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ
    (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → V₂ →L[ℝ] V₃} (hf : Continuous f) (hfc : HasCompactSupport f)
        (hfU : tsupport f ⊆ U)
    {K : EuclideanSpace ℝ (Fin 3) → V₁ →L[ℝ] V₂} (hK : ContinuousOn K {z | z ≠ 0 ∧ y + z ∈ U})
    (hU : IsOpen U) {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ z : EuclideanSpace ℝ (Fin 3), z ≠ 0 → ‖z‖ < δ → ‖K z‖ ≤ C * ‖z‖ ^ (-2 : ℤ)) :
    Integrable fun x => (f x).comp (K (x - y)) := by
  set Φ : EuclideanSpace ℝ (Fin 3) → V₁ →L[ℝ] V₃ := fun x => (f x).comp (K (x - y))
  have hcont : ContinuousOn Φ {y}ᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxs : x ∈ tsupport f
    · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 3) | z ≠ 0 ∧ y + z ∈ U} :=
        isOpen_ne.inter (hU.preimage (continuous_const.add continuous_id))
      have hmem : x - y ∈ {z : EuclideanSpace ℝ (Fin 3) | z ≠ 0 ∧ y + z ∈ U} :=
        ⟨sub_ne_zero.2 hx, by simpa using hfU hxs⟩
      exact hf.continuousAt.clm_comp
        ((hK.continuousAt (hopen.mem_nhds hmem)).comp (f := fun x => x - y) (by fun_prop))
    · refine (continuousAt_const (y := (0 : V₁ →L[ℝ] V₃))).congr ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxs] with w hw
      simp [Φ, image_eq_zero_of_notMem_tsupport hw]
  have hmeas : AEStronglyMeasurable Φ volume := by
    have := hcont.aestronglyMeasurable (μ := volume) (measurableSet_singleton y).compl
    rwa [restrict_compl_singleton] at this
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball y
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  have hM0 : 0 ≤ M := (norm_nonneg (f y)).trans (hM y)
  have hk : IsCompact (tsupport f \ ball y δ) := hfc.isCompact.diff isOpen_ball
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn (f := Φ) (hcont.mono fun x hx h => by
    exact hx.2 (by rw [mem_singleton_iff.1 h]; exact mem_ball_self hδ))
  set D' : ℝ := max (M * C) (max D 0 * r ^ 2)
  have hbound : ∀ x, ‖Φ x‖ ≤ (ball y r).indicator (fun x => |D'| * ‖x - y‖ ^ (-2 : ℤ)) x +
      ({y} : Set (EuclideanSpace ℝ (Fin 3))).indicator (fun _ => ‖Φ y‖) x := by
    intro x
    rcases eq_or_ne x y with rfl | hxy
    · simp only [indicator_of_mem (mem_singleton x)]
      exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by positivity) _)
    rw [indicator_of_notMem (s := ({y} : Set (EuclideanSpace ℝ (Fin 3)))) (by simpa using hxy),
        add_zero]
    by_cases hxs : x ∈ tsupport f
    · rw [indicator_of_mem (hr hxs)]
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self D') (zpow_nonneg hpos.le _))
      by_cases hxd : ‖x - y‖ < δ
      · calc ‖Φ x‖ ≤ ‖f x‖ * ‖K (x - y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M * (C * ‖x - y‖ ^ (-2 : ℤ)) :=
            mul_le_mul (hM x) (hb _ (sub_ne_zero.2 hxy) hxd) (norm_nonneg _) hM0
          _ ≤ D' * ‖x - y‖ ^ (-2 : ℤ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _)
      · have hd : x ∈ tsupport f \ ball y δ := ⟨hxs, by rwa [mem_ball_iff_norm]⟩
        have hr' : ‖x - y‖ < r := mem_ball_iff_norm.1 (hr hxs)
        calc ‖Φ x‖ ≤ max D 0 := (hD x hd).trans (le_max_left _ _)
          _ = max D 0 * ‖x - y‖ ^ 2 * ‖x - y‖ ^ (-2 : ℤ) := by
            rw [show ‖x - y‖ ^ (-2 : ℤ) = (‖x - y‖ ^ 2)⁻¹ by
              rw [zpow_neg]; norm_cast]
            field_simp
          _ ≤ max D 0 * r ^ 2 * ‖x - y‖ ^ (-2 : ℤ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hpos.le hr'.le 2) (le_max_right _ _)) (zpow_nonneg hpos.le _)
          _ ≤ D' * ‖x - y‖ ^ (-2 : ℤ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg hpos.le _)
    · have h0 : Φ x = 0 := by simp [Φ, image_eq_zero_of_notMem_tsupport hxs]
      rw [h0, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  refine Integrable.mono' ?_ hmeas (Eventually.of_forall hbound)
  refine Integrable.add ?_ ?_
  · refine (IntegrableOn.integrable_indicator ?_ measurableSet_ball)
    have h := (((integrable_indicator_iff measurableSet_ball).2
      ((integrableOn_norm_zpow r).const_mul |D'|)).comp_sub_right y)
    refine (integrable_indicator_iff measurableSet_ball).1 (h.congr
        (Eventually.of_forall fun x => ?_))
    simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
  · exact (integrable_indicator_iff (measurableSet_singleton y)).2
      (integrableOn_const (by simp))

end Gauge.AxelrodSinger.Parametrix
