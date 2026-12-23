/-
Parallel frames off thin sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Connected

/-!
# Parallel frames off thin sets

A bundle which has parallel frames near the points of a dense set has no curvature.  As thin sets do
not separate connected open sets, parallel sections off a thin set continue over it where there is
no curvature.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.curvatureMap_eq_zero_of_isParallelAt`,
  `FurtherProofs.InstantonKnot.MetricBundle.curvatureMap_eq_zero_of_frequently`: the curvature.
* `FurtherProofs.InstantonKnot.IsThin.exists_isParallelAt`,
  `FurtherProofs.InstantonKnot.IsThin.exists_parallelFrame`: sections and frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {x : M}

namespace MetricBundle

variable {T : MetricFrame I M n} {F : MetricBundle T V}

/-- **Parallel frames** have no curvature. -/
theorem curvatureMap_eq_zero_of_isParallelAt {P : M → V ≃ₗᵢ[ℝ] V}
    (h : ∀ q, ∀ᶠ z in 𝓝 x, F.IsParallelAt (fun z => P z q) z) (i j : Fin n) :
    F.curvatureMap i j x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨q, rfl⟩ := (P x).surjective p
  have h1 : F.gradient (fun z => P z q) =ᶠ[𝓝 x] fun _ => 0 := (h q).mono fun z hz => hz.2
  refine (extDeriv_gradient (h q).self_of_nhds.1 i j).symm.trans ?_
  have h2 (i : Fin n) : F.forms.deriv i (F.gradient fun z => P z q) x = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V => a i)
      (gradient_eq_zero_of_notMem_tsupport (F := F.forms) (notMem_tsupport_iff_eventuallyEq.2 h1))
  rw [extDeriv, h2, h2]
  exact sub_zero 0

omit [I.Boundaryless] in
private theorem continuousAt_gaugeCurvature {k : T.Index} (hk : x ∈ T.source k) (i j : Fin n) :
    ContinuousAt (F.gaugeCurvature k i j) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (i : Fin n) := F.contMDiffAt_gaugeForm hk i
  have h2 (i j : Fin n) : ContinuousAt (frameDeriv (T.gauge k) i (F.gaugeForm k j)) x :=
    (contMDiffAt_frameDeriv ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i)
      (h1 j)).continuousAt
  have h3 (i j : Fin n) : ContinuousAt (fun y => F.gaugeForm k i y * F.gaugeForm k j y) x :=
    (h1 i).continuousAt.mul (h1 j).continuousAt
  exact (((h2 i j).sub (h2 j i)).add ((h3 i j).sub (h3 j i))).sub
    (tendsto_finsetSum _ fun m _ => (T.contMDiffAt_bracket hk i j m).continuousAt.smul
      (h1 m).continuousAt)

/-- The curvature vanishes at a point if it does at points as near as one likes. -/
theorem curvatureMap_eq_zero_of_frequently (h : ∃ᶠ z in 𝓝 x, ∀ i j, F.curvatureMap i j z = 0)
    (i j : Fin n) : F.curvatureMap i j x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hk := T.mem_source_index x
  have h1 (i j : Fin n) : F.gaugeCurvature (T.index x) i j x = 0 :=
    isClosed_singleton.mem_of_frequently_of_tendsto
      ((h.and_eventually ((T.isOpen_source _).mem_nhds hk)).mono fun z hz =>
        gaugeCurvature_eq_zero_of_curvatureMap hz.1 hz.2 i j) (continuousAt_gaugeCurvature hk i j)
  simp [curvatureMap, h1]

end MetricBundle

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M n} {F : MetricBundle T V} {S : Set M}

/-- Near a point there is a parallel frame in which the given sections are constant. -/
private theorem IsThin.exists_frame (hS : IsThin T S)
    (hF : ∀ᶠ z in 𝓝 x, ∀ i j, F.curvatureMap i j z = 0) {ι : Type*} {u : ι → M → V}
    (hu : ∀ᶠ z in 𝓝 x, z ∉ S → ∀ i, F.IsParallelAt (u i) z) :
    ∃ (P : M → V ≃ₗᵢ[ℝ] V) (y : M), ∀ᶠ z in 𝓝 x, (∀ q, F.IsParallelAt (fun z => P z q) z) ∧
      (z ∉ S → ∀ i, u i z = P z ((P y).symm (u i y))) := by
  obtain ⟨U, P, hU, hxU, hP⟩ := MetricBundle.exists_parallelFrame hF
  obtain ⟨W, hW, hWo, hxW, hWc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
    (hu.and (hU.mem_nhds hxU))
  obtain ⟨y, hyS, hyW⟩ := hS.dense_compl.inter_open_nonempty W hWo ⟨x, hxW⟩
  refine ⟨P, y, eventually_of_mem (hWo.mem_nhds hxW) fun z hz =>
    ⟨fun q => hP q z (hW hz).2, fun hzS i => ?_⟩⟩
  exact MetricBundle.eqOn_of_isParallelAt (hWo.sdiff hS.isClosed) (hS.isPreconnected_diff hWo hWc)
    (fun z hz => (hW hz.1).1 hz.2 i) (fun z hz => hP _ z (hW hz.1).2) ⟨hyS, hyW⟩
    ((P y).apply_symm_apply (u i y)).symm ⟨hz, hzS⟩

/-- **Parallel sections off a thin set** continue over it where there is no curvature. -/
theorem IsThin.exists_isParallelAt (hS : IsThin T S)
    (hF : ∀ᶠ z in 𝓝 x, ∀ i j, F.curvatureMap i j z = 0) {u : M → V}
    (hu : ∀ᶠ z in 𝓝 x, z ∉ S → F.IsParallelAt u z) :
    ∃ v, ∀ᶠ z in 𝓝 x, F.IsParallelAt v z ∧ (z ∉ S → u z = v z) :=
  let ⟨_, _, h⟩ := hS.exists_frame (u := fun _ : Unit => u) hF (hu.mono fun _ hz hzS _ => hz hzS)
  ⟨_, h.mono fun _ hz => ⟨hz.1 _, fun hzS => hz.2 hzS ()⟩⟩

/-- **Parallel frames off a thin set** continue over it. -/
theorem IsThin.exists_parallelFrame (hS : IsThin T S) {P : M → V ≃ₗᵢ[ℝ] V}
    (h : ∀ᶠ z in 𝓝 x, z ∉ S → ∀ q, F.IsParallelAt (fun z => P z q) z) :
    ∃ P' : M → V ≃ₗᵢ[ℝ] V, ∀ᶠ z in 𝓝 x,
      (∀ q, F.IsParallelAt (fun z => P' z q) z) ∧ (z ∉ S → P z = P' z) := by
  have hF : ∀ᶠ z in 𝓝 x, ∀ i j, F.curvatureMap i j z = 0 := h.eventually_nhds.mono fun z hz =>
    MetricBundle.curvatureMap_eq_zero_of_frequently <|
      ((mem_closure_iff_frequently.1 (hS.dense_compl z)).and_eventually hz.eventually_nhds).mono
        fun w hw => MetricBundle.curvatureMap_eq_zero_of_isParallelAt fun q =>
          (hw.2.and (hS.isClosed.isOpen_compl.mem_nhds hw.1)).mono fun v hv => hv.1 hv.2 q
  obtain ⟨Q, y, hQ⟩ := hS.exists_frame (u := fun q z => P z q) hF h
  exact ⟨fun z => ((P y).trans (Q y).symm).trans (Q z), hQ.mono fun z hz =>
    ⟨fun q => hz.1 _, fun hzS => LinearIsometryEquiv.ext (hz.2 hzS)⟩⟩

end FurtherProofs.InstantonKnot
