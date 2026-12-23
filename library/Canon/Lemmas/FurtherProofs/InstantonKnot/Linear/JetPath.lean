/-
Sections of class `L²_1` over a cylinder as continuous paths.
-/
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceSquare

/-!
# Sections of class `L²_1` as paths

A section of class `L²_1` over the cylinder of a closed manifold is a continuous and bounded path in
the completion of the smooth sections over the slice.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.slicePath F`: the path.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsJet.slicePath_apply`: smooth sections.
* `FurtherProofs.InstantonKnot.MetricBundle.coeFn_sliceEquiv_jetValue`: the path as a square
  integrable function.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : ℝ × N → V}

variable (F) in
/-- The path of a smooth section as a bounded continuous function. -/
private def smoothPath :
    F.cylinder.smoothSections →ₗ[ℝ] ℝ →ᵇ Completion (SmoothSection F) where
  toFun w := .ofNormedAddCommGroup (fun t => ((isJet_smoothJet w).isSmooth.path t : Completion _))
    ((Completion.continuous_coe _).comp (isJet_smoothJet w).isSmooth.continuous_path)
    (2 * ‖F.cylinder.smoothJet w‖) fun t =>
      (Completion.norm_coe _).trans_le ((isJet_smoothJet w).norm_path_le t)
  map_add' w v := BoundedContinuousFunction.ext fun t => Completion.coe_add
    ((isJet_smoothJet w).isSmooth.path t) ((isJet_smoothJet v).isSmooth.path t)
  map_smul' c w := BoundedContinuousFunction.ext fun t => Completion.coe_smul c
    ((isJet_smoothJet w).isSmooth.path t)

private theorem norm_smoothPath_le (w : F.cylinder.smoothSections) :
    ‖F.smoothPath w‖ ≤ 2 * ‖F.cylinder.smoothJet w‖ :=
  (BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
    (Completion.norm_coe _).trans_le ((isJet_smoothJet w).norm_path_le t)

variable (F) in
/-- **Sections of class `L²_1` over a cylinder** as continuous paths. -/
def slicePath : F.cylinder.jets →L[ℝ] ℝ →ᵇ Completion (SmoothSection F) :=
  F.smoothPath.extendOfNorm F.cylinder.smoothJet

/-- The path of a smooth section. -/
theorem IsJet.slicePath_apply {J : F.cylinder.jets} (hJ : F.cylinder.IsJet J.1 u) (t : ℝ) :
    F.slicePath J t = hJ.isSmooth.path t := by
  have h1 : F.cylinder.smoothJet ⟨u, J, hJ⟩ = J :=
    Subtype.ext ((isJet_smoothJet ⟨u, J, hJ⟩).eq hJ)
  have h2 := LinearMap.extendOfNorm_eq (denseRange_smoothJet (F := F.cylinder))
    ⟨2, norm_smoothPath_le⟩ ⟨u, J, hJ⟩
  rw [h1] at h2
  exact congrArg (· t) h2

theorem norm_slicePath_apply_le (J : F.cylinder.jets) (t : ℝ) : ‖F.slicePath J t‖ ≤ 2 * ‖J‖ :=
  jets_induction (P := fun J => ‖F.slicePath J t‖ ≤ 2 * ‖J‖)
    (isClosed_le (by fun_prop) (by fun_prop))
    (fun J w _ hJ => by
      rw [hJ.slicePath_apply, Completion.norm_coe]
      exact hJ.norm_path_le t) J

/-- **The path of a section** as a square integrable function. -/
theorem coeFn_sliceEquiv_jetValue (J : F.cylinder.jets) :
    F.sliceEquiv (F.cylinder.jetValue J) =ᵐ[volume] F.slicePath J := by
  refine jets_induction (P := fun J => F.sliceEquiv (F.cylinder.jetValue J) =ᵐ[volume]
    F.slicePath J) (IsSeqClosed.isClosed fun K J hK hJ => ?_) (fun J w _ hJ => ?_) J
  · have h1 := tendstoInMeasure_of_tendsto_Lp
      (((F.sliceEquiv.continuous.comp F.cylinder.jetValue.continuous).tendsto J).comp hJ)
    have h2 := tendstoInMeasure_of_tendsto_Lp
      ((((FloerAnalysis.toLpTop volume).continuous.comp F.slicePath.continuous).tendsto J).comp hJ)
    have h3 (f : ℝ →ᵇ Completion (SmoothSection F)) : FloerAnalysis.toLpTop volume f =ᵐ[volume] f :=
      MemLp.coeFn_toLp (FloerAnalysis.memLp_top_of_boundedContinuous f)
    exact tendstoInMeasure_ae_unique h1
      (h2.congr (fun k => (h3 _).trans (mem_ofPred.1 (hK k)).symm) (h3 _))
  · refine (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq).trans (.of_forall fun t => ?_)
    exact (hJ.slicePath_apply t).symm

end FurtherProofs.InstantonKnot.MetricBundle
