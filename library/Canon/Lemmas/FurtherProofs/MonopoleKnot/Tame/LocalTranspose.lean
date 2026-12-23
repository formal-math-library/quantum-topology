/-
The transpose of an average over segments in a chart.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalBound

/-!
# The transpose of an average in a chart

For the volume of a frame the transpose of an average over segments in a chart is an average of
the same kind: the density of the volume in the chart moves from one cut-off to the other.

## Main result

* `FurtherProofs.MonopoleKnot.exists_transpose_localAverage`: the transpose.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Module Manifold Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {x₀ : Y} {ζ η : Y → ℝ} {R : ℝ} {κ : Space × Space × ℝ → ℝ}

/-- A cut-off function times a function that is smooth in the chart. -/
theorem IsChartCutoff.mul_comp (hη : IsChartCutoff x₀ η) {g : Space → ℝ}
    (hg : ContDiffOn ℝ ∞ g (extChartAt (𝓡 3) x₀).target) :
    IsChartCutoff x₀ fun y => η y * g (extChartAt (𝓡 3) x₀ y) := by
  have hsub : tsupport (fun y => η y * g (extChartAt (𝓡 3) x₀ y)) ⊆ tsupport η :=
    tsupport_mul_subset_left
  refine ⟨fun y => ?_, hη.hasCompactSupport.mul_right, hsub.trans hη.tsupport_subset⟩
  by_cases hy : y ∈ (extChartAt (𝓡 3) x₀).source
  · have hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, Space) ∞ (extChartAt (𝓡 3) x₀) y :=
      contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (𝓡 3)])
    exact hη.contMDiff.contMDiffAt.mul ((hg.contDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds
        ((extChartAt (𝓡 3) x₀).map_source hy))).contMDiffAt.comp y hφ)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds
      fun h => hy (hη.tsupport_subset h)] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **The transpose of an average.** -/
theorem exists_transpose_localAverage (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (hζ : IsChartCutoff x₀ ζ) (hη : IsChartCutoff x₀ η) (hκ : ContDiff ℝ ∞ κ) (R : ℝ) :
    ∃ ζ' η' : Y → ℝ, IsChartCutoff x₀ ζ' ∧ IsChartCutoff x₀ η' ∧
      ∀ u v : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ v →
        ∫ y, v y * localAverage x₀ ζ η R κ u y ∂frameVolume e =
          ∫ y, u y * localAverage x₀ η' ζ' R (transposeWeight κ) v y ∂frameVolume e := by
  set μ := (finBasis ℝ Space).addHaar
  have hμ : μ = Measure.addHaarScalarFactor μ volume • volume :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  set J : Space → ℝ := fun x => (chartDensity e x₀ x).toReal
  have hJ : ContDiffOn ℝ ∞ J (extChartAt (𝓡 3) x₀).target := contDiffOn_toReal_chartDensity he x₀
  have hJ0 : ∀ x ∈ (extChartAt (𝓡 3) x₀).target, J x ≠ 0 := fun x hx =>
    (toReal_chartDensity_pos he x₀ hx).ne'
  have hζ' := hζ.mul_comp hJ
  have hη' := hη.mul_comp (g := fun x => (J x)⁻¹) (hJ.inv hJ0)
  refine ⟨_, _, hζ', hη', fun u v hu hv => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have hκ' := contDiff_transposeWeight hκ
  have hint : ∀ q : Y → ℝ, Continuous q → Integrable q (frameVolume e) := fun q hq =>
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : ∀ {ζ η : Y → ℝ} {κ : Space × Space × ℝ → ℝ} {u : Y → ℝ}, IsChartCutoff x₀ ζ →
      IsChartCutoff x₀ η → ContDiff ℝ ∞ κ → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u →
      Continuous (localAverage x₀ ζ η R κ u) := fun h1 h2 h3 h4 =>
    ((isSmoothFunctionFamily_localAverage (P := ℝ) (R := R) h1 h2 h3
      (isSmoothFunctionFamily_const h4)).comp
        (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)).continuous
  set f : Space → ℝ := chartExtend (𝓡 3) x₀ fun y => η y • u y
  set g : Space → ℝ := chartExtend (𝓡 3) x₀ fun y =>
    (ζ y * J (extChartAt (𝓡 3) x₀ y)) • v y
  have hTm : MeasurableSet (extChartAt (𝓡 3) x₀).target := measurableSet_extChartAt_target (𝓡 3) x₀
  have key : ∀ (q : Y → ℝ) (h : Space → ℝ), Continuous q →
      (∀ y ∉ (extChartAt (𝓡 3) x₀).source, q y = 0) →
      (∀ x ∉ (extChartAt (𝓡 3) x₀).target, h x = 0) →
      (∀ x ∈ (extChartAt (𝓡 3) x₀).target, J x * q ((extChartAt (𝓡 3) x₀).symm x) = h x) →
      ∫ y, q y ∂frameVolume e = ∫ x, h x ∂μ := fun q h hq hq0 hh0 hqh => by
    rw [extChartAt_source] at hq0
    rw [(integral_eq_integral_chart he x₀ (hint q hq) hq0).2]
    exact (setIntegral_congr_fun hTm hqh).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hh0)
  have h1 : ∫ y, v y * localAverage x₀ ζ η R κ u y ∂frameVolume e =
      ∫ x, g x * segmentAverage R κ f x ∂μ := by
    refine key _ _ (hv.continuous.mul (hs hζ hη hκ hu)) (fun y hy => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · rw [localAverage_eq_zero fun h => hy (hζ.tsupport_subset h), mul_zero]
    · simp only [g, chartExtend, indicator_of_notMem hx, zero_mul]
    · have hA : localAverage x₀ ζ η R κ u ((extChartAt (𝓡 3) x₀).symm x) =
          ζ ((extChartAt (𝓡 3) x₀).symm x) * segmentAverage R κ f x := by
        rw [localAverage, (extChartAt (𝓡 3) x₀).right_inv hx]
        rfl
      simp only [g, chartExtend_apply x₀ _ hx, hA, (extChartAt (𝓡 3) x₀).right_inv hx, smul_eq_mul]
      ring
  have h2 : ∫ y, u y * localAverage x₀ (fun y => η y * (J (extChartAt (𝓡 3) x₀ y))⁻¹)
      (fun y => ζ y * J (extChartAt (𝓡 3) x₀ y)) R (transposeWeight κ) v y ∂frameVolume e =
      ∫ x, f x * segmentAverage R (transposeWeight κ) g x ∂μ := by
    refine key _ _ (hu.continuous.mul (hs hη' hζ' hκ' hv)) (fun y hy => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · rw [localAverage_eq_zero fun h => hy (hη'.tsupport_subset h), mul_zero]
    · simp only [f, chartExtend, indicator_of_notMem hx, zero_mul]
    · have hA : localAverage x₀ (fun y => η y * (J (extChartAt (𝓡 3) x₀ y))⁻¹)
          (fun y => ζ y * J (extChartAt (𝓡 3) x₀ y)) R (transposeWeight κ) v
          ((extChartAt (𝓡 3) x₀).symm x) = η ((extChartAt (𝓡 3) x₀).symm x) * (J x)⁻¹ *
            segmentAverage R (transposeWeight κ) g x := by
        rw [localAverage, (extChartAt (𝓡 3) x₀).right_inv hx]
        rfl
      simp only [f, chartExtend_apply x₀ _ hx, hA, smul_eq_mul]
      have := hJ0 x hx
      field_simp
  rw [h1, h2, hμ, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_mul_segmentAverage hκ.continuous (continuous_chartExtend hη hu)
      (continuous_chartExtend hζ' hv)]
  refine HasCompactSupport.intro hζ'.isCompact_image fun x hx =>
    chartExtend_eq_zero x₀ (fun y hy => ?_) hx
  rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

end FurtherProofs.MonopoleKnot
