/-
The smooth sections of a metric bundle over a closed manifold as an inner product space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Sections

/-!
# The inner product space of smooth sections

The smooth sections of a metric bundle over a closed manifold, with the integral of the pointwise
inner product for the volume, form an inner product space, not a complete one.

## Main definitions

* `FurtherProofs.InstantonKnot.SmoothSection`: the space.

## Main results

* `FurtherProofs.InstantonKnot.SmoothSection.inner_def`: its inner product.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]

variable [I.Boundaryless]

/-- The sections over the charts are the smooth ones. -/
theorem MetricBundle.mem_sections_iff (F : MetricBundle T V) {u : M → V} :
    u ∈ F.sectionCharts.sections ↔ F.IsSmooth u := by
  refine ⟨fun h => MetricBundle.isSmooth_of_forall fun x => ⟨T.index x, T.mem_source_index x, ?_⟩,
    fun h => ⟨fun _ => Submodule.mem_top, fun c => ?_⟩⟩
  · let c : T.Base := x
    have h2 : ContDiffAt ℝ ∞ (F.sectionCharts.reading c u) (extChartAt I c c) :=
      (h.2 c).contDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds (mem_extChartAt_target c))
    have h3 : ContDiffAt ℝ ∞ (F.sectionCharts.reading c u) (extChartAt I x x) := h2
    refine (h3.contMDiffAt.comp x (contMDiffAt_extChartAt (I := I) (x := x))
      ).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    have e : (extChartAt I x).symm (extChartAt I x y) = y := (extChartAt I x).left_inv hy
    exact congrArg (fun z => F.turn (T.index x) z (u z)) e.symm
  · exact ((h (T.index c)).comp ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M)
      (Refined.toBase c)).mono (Refined.extChartAt_target_subset c)) fun y hy =>
        Refined.toBase_symm_mem c hy).contDiffOn

variable [T2Space M] [CompactSpace M]

/-- The smooth sections of a bundle over a closed manifold, with the inner product of `L²`. -/
def SmoothSection (F : MetricBundle T V) : Type _ :=
  F.sectionCharts.sections

namespace SmoothSection

variable {F : MetricBundle T V}

instance : NormedAddCommGroup (SmoothSection F) :=
  F.sectionCharts.normedAddCommGroup (finBasis ℝ E).addHaar

instance : InnerProductSpace ℝ (SmoothSection F) :=
  F.sectionCharts.innerProductSpace (finBasis ℝ E).addHaar

instance : FunLike (SmoothSection F) M V where
  coe u := u.1
  coe_injective := Subtype.val_injective

/-- A smooth section as an element of the space. -/
def mk (F : MetricBundle T V) (u : M → V) (hu : F.IsSmooth u) : SmoothSection F :=
  ⟨u, F.mem_sections_iff.2 hu⟩

omit [T2Space M] [CompactSpace M] in
/-- The values of a smooth section. -/
@[simp]
theorem coe_mk (u : M → V) (hu : F.IsSmooth u) : ⇑(mk F u hu) = u := rfl

omit [T2Space M] [CompactSpace M] in
/-- The elements of the space are smooth. -/
theorem isSmooth (u : SmoothSection F) : F.IsSmooth u :=
  F.mem_sections_iff.1 u.2

/-- The values of a sum. -/
@[simp]
theorem coe_add (u v : SmoothSection F) : ⇑(u + v) = ⇑u + ⇑v := rfl

/-- The values of a difference. -/
@[simp]
theorem coe_sub (u v : SmoothSection F) : ⇑(u - v) = ⇑u - ⇑v := rfl

/-- The values of zero. -/
@[simp]
theorem coe_zero : ⇑(0 : SmoothSection F) = 0 := rfl

/-- The values of a multiple. -/
@[simp]
theorem coe_smul (c : ℝ) (u : SmoothSection F) : ⇑(c • u) = c • ⇑u := rfl

variable [MeasurableSpace M] [BorelSpace M]

/-- **The inner product is the integral of the pointwise one.** -/
theorem inner_def (u v : SmoothSection F) : ⟪u, v⟫ = ∫ x, ⟪u x, v x⟫ ∂T.volume := by
  have hc : Continuous fun x => ⟪u x, v x⟫ := (u.isSmooth.contMDiff_inner v.isSmooth).continuous
  have hD : IsContinuousDensity I fun x : M => T.density x * ⟪u x, v x⟫ := fun c => by
    refine ContinuousOn.congr (f := fun x =>
      (chartDensity T.frame c (extChartAt I c x)).toReal * ⟪u x, v x⟫)
      (((T.contDiffOn_toReal_chartDensity c).continuousOn.comp (continuousOn_extChartAt c)
        (extChartAt I c).mapsTo).mul hc.continuousOn) fun x hx => ?_
    rw [smul_eq_mul, ← mul_assoc, T.chartJac_mul_density c hx]
  have h1 : ⟪u, v⟫ = ∑ c ∈ DiracSystem.SectionCharts.chartIndex I M,
      chartIntegral I (finBasis ℝ E).addHaar (fun x : M => T.density x * ⟪u x, v x⟫) c
        ((chartPartition I M).1 c) := by
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
      (Refined.sum_chartIntegral (U := T.nhd) (finBasis ℝ E).addHaar hD)
    exact congrArg (fun D => chartIntegral I (finBasis ℝ E).addHaar D c _)
      (funext fun x => congrArg _ ((F.turn (T.index x) x).inner_map_map _ _))
  have h2 : ∀ c : M, ∫ x, (chartPartition I M).1 c x * ⟪u x, v x⟫ ∂T.volume =
      chartIntegral I (finBasis ℝ E).addHaar (fun x : M => T.density x * ⟪u x, v x⟫) c
        ((chartPartition I M).1 c) := fun c => by
    have hs := DiracSystem.SectionCharts.tsupport_chartPartition (I := I) c
    have hf : Continuous fun x => (chartPartition I M).1 c x * ⟪u x, v x⟫ :=
      ((chartPartition I M).1 c).contMDiff.continuous.mul hc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (chartAt H c).source) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (extChartAt_source I c ▸ hs h), zero_mul],
      frameVolume_restrict_chartAt_source, T.integral_chartVolume c hf.aestronglyMeasurable]
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun y hy => ?_
    have e := T.chartJac_mul_density c ((extChartAt I c).map_target hy)
    rw [(extChartAt I c).right_inv hy] at e
    simp only [smul_eq_mul, ← e]
    ring
  have hi : ∀ c : M, Integrable (fun x => (chartPartition I M).1 c x * ⟪u x, v x⟫) T.volume :=
    fun c => Continuous.integrable_of_hasCompactSupport
      (((chartPartition I M).1 c).contMDiff.continuous.mul hc) (HasCompactSupport.of_compactSpace _)
  rw [h1, ← Finset.sum_congr rfl fun c _ => h2 c, ← integral_finsetSum _ fun c _ => hi c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul, DiracSystem.SectionCharts.sum_chartPartition, one_mul]

end SmoothSection

end FurtherProofs.InstantonKnot

end
