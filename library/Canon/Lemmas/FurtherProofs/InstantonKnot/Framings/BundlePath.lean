/-
Weighted paths of smooth sections of a metric bundle along maps to the manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ReadingPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field

/-!
# Weighted paths of sections along a map

A path of smooth sections of a metric bundle over a closed manifold whose readings are bounded by a
weight has components bounded by the weight in all coordinates and frames, and is given by such
components.  Its derivative in time, taken in square mean, is the derivative at each point.

## Main results

* `FurtherProofs.InstantonKnot.IsReadingPath.isWeightedOn`: the components.
* `FurtherProofs.InstantonKnot.isReadingPath_of_forall`: paths given by components.
* `FurtherProofs.InstantonKnot.hasDerivAt_apply`: the derivative at a point.
-/

open Set Module MeasureTheory Manifold Filter UniformSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : ℝ → ℝ} {p : ℝ → SmoothSection F}
  {E' G : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- Each point lies in one of the charts of the readings. -/
theorem exists_mem_extChartAt_source (T : MetricFrame I M n) (x : M) :
    ∃ c : DiracSystem.SectionCharts.chartIndex I T.Base,
      (x : T.Base) ∈ (extChartAt I c.1).source := by
  by_contra! h0
  have h1 := DiracSystem.SectionCharts.sum_chartPartition (I := I) (M := T.Base) x
  rw [Finset.sum_eq_zero fun c hc => by_contra fun hcx => h0 ⟨c, hc⟩
    (DiracSystem.SectionCharts.tsupport_chartPartition c (subset_tsupport _ hcx))] at h1
  exact zero_ne_one h1

/-- **The components of a weighted path** in coordinates `φ` and a field `C` of linear maps which
carries smooth sections to smooth functions. -/
theorem IsReadingPath.isWeightedOn (hp : IsReadingPath F.readings w p) (hw : ∀ t, 0 ≤ w t)
    {O : Set E'} (hO : IsOpen O) {φ : E' → M} (hφ : ContMDiffOn 𝓘(ℝ, E') I ∞ φ O)
    {C : E' → V →ₗ[ℝ] G} (hC : ∀ u : SmoothSection F, ContDiffOn ℝ ∞ (fun y => C y (u (φ y))) O) :
    IsWeightedOn w O fun z => C z.2 (p z.1 (φ z.2)) := by
  refine .of_forall_exists hw fun y₀ hy₀ => ?_
  obtain ⟨⟨c, hc⟩, hs⟩ := exists_mem_extChartAt_source T (φ y₀)
  set k := T.index c
  set O' := O ∩ φ ⁻¹' (extChartAt I c).source
  have hO' : IsOpen O' := hφ.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source c)
  have hk : ∀ y ∈ O', φ y ∈ T.source k := fun y hy => ((Refined.extChartAt_source c).subset hy.2).2
  let L : E' → V →L[ℝ] G := fun y =>
    (C y ∘ₗ (F.turn k (φ y)).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ L O' := contDiffOn_clm_apply.2 fun v y hy => by
    obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq (hk y hy) v
    refine ((((hC (.mk F u hu)).contDiffAt (hO.mem_nhds hy.1)).congr_of_eventuallyEq
      ?_).contDiffWithinAt)
    filter_upwards [(hφ.continuousOn.continuousAt (hO.mem_nhds hy.1)).eventually h] with z hz
    rw [← hz]
    exact congrArg (C z) ((F.turn k (φ z)).symm_apply_apply (u (φ z)))
  have hψ : ContDiffOn ℝ ∞ (fun y => extChartAt I c (φ y)) O' :=
    ((contMDiffOn_extChartAt (n := ∞) (I := I) (x := Refined.toBase c)).comp
      (hφ.mono inter_subset_left) fun y hy => by
        simpa using ((Refined.extChartAt_source c).subset hy.2).1).contDiffOn
  refine ⟨O', hO', ⟨hy₀, hs⟩, ((hp ⟨c, hc⟩).transfer (F.readings.isOpen_domain _) hw hO' hψ
    (fun y hy => (extChartAt I c).map_source hy.2) hL).congr hO' fun t y hy => ?_⟩
  have h1 : F.readings.read ⟨c, hc⟩ (p t) (extChartAt I c (φ y)) = F.turn k (φ y) (p t (φ y)) :=
    congrArg (fun z => F.turn k z (p t z)) ((extChartAt I c).left_inv hy.2)
  exact congrArg (C y) ((congrArg _ h1).trans ((F.turn k (φ y)).symm_apply_apply _)).symm

/-- **Paths given in coordinates.**  A path of sections is weighted if over each gauge it is a
weighted function of the time and of coordinates. -/
theorem isReadingPath_of_forall (hw : ∀ t, 0 ≤ w t) {O : T.Index → Set E'} {ψ : T.Index → M → E'}
    {f : T.Index → ℝ × E' → V} (hO : ∀ k, IsOpen (O k))
    (hψ : ∀ k, ContMDiffOn I 𝓘(ℝ, E') ∞ (ψ k) (T.source k))
    (hm : ∀ k, MapsTo (ψ k) (T.source k) (O k)) (hf : ∀ k, IsWeightedOn w (O k) (f k))
    (e : ∀ k t, ∀ x ∈ T.source k, F.read k (p t) x = f k (t, ψ k x)) :
    IsReadingPath F.readings w p := fun c => by
  set k := T.index (c : T.Base)
  have hk : ∀ y ∈ F.readings.domain c, ((extChartAt I (c : T.Base)).symm y : M) ∈ T.source k :=
    fun y hy => Refined.toBase_symm_mem (c : T.Base) hy
  have h := (hf k).transfer (hO k) hw (F.readings.isOpen_domain c)
    (ψ := fun y => ψ k ((extChartAt I (c : T.Base)).symm y))
    ((hψ k).comp ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M)
      (Refined.toBase (c : T.Base))).mono (Refined.extChartAt_target_subset (c : T.Base)))
        hk).contDiffOn (fun y hy => hm k (hk y hy)) (L := fun _ => ContinuousLinearMap.id ℝ V)
          contDiffOn_const
  exact h.congr (F.readings.isOpen_domain c) fun t y hy => e k t _ (hk y hy)

variable {ι : Type*} [Fintype ι] {bas : Basis ι ℝ E} {D : End ℝ (SmoothSection F)} {a b}
  (h : F.readings.IsDirac bas D a b)

/-- **The derivative at a point** of a weighted path. -/
theorem hasDerivAt_apply {r s : ℝ} (hp : p ∈ weightedPaths h.solvableOperator r s)
    {q : SmoothSection F} {t : ℝ}
    (hq : HasDerivAt (fun s => (p s : Completion (SmoothSection F))) q t) (x : M) :
    HasDerivAt (fun s => p s x) (q x) t := by
  obtain ⟨q', -, hq'⟩ := exists_derivative (hasSmoothCore_of_isDirac h) hp
  obtain rfl : q = q' t := by
    have h1 := hq' 0 t
    simp only [SpectralFlow.SolvableOperator.embed_zero] at h1
    exact Completion.coe_injective _ (hq.unique h1)
  obtain ⟨c, hc⟩ := exists_mem_extChartAt_source T x
  obtain ⟨L, -, hL⟩ :=
    h.exists_contDiffOn_evaluation (k := 0) (m := 1 + Fintype.card ι) (by omega) c
  have key (u : SmoothSection F) : u x = (F.turn (T.index c.1) x).symm
      (L (extChartAt I c.1 x) (h.solvableOperator.embed (1 + Fintype.card ι) u)) := by
    rw [hL _ ((extChartAt I c.1).map_source hc)]
    refine ((F.turn (T.index c.1) x).symm_apply_apply (u x)).symm.trans (congrArg _ ?_)
    exact congrArg (fun z => F.turn (T.index c.1) z (u z)) ((extChartAt I c.1).left_inv hc).symm
  simp only [key]
  exact (F.turn (T.index c.1) x).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
    ((L (extChartAt I c.1 x)).hasFDerivAt.comp_hasDerivAt t (hq' (1 + Fintype.card ι) t))

end FurtherProofs.InstantonKnot
