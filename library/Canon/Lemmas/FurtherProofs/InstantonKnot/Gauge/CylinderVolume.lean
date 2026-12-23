/-
The volume of a cylinder over a Riemannian manifold.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Manifold.Orientation.Prod

/-!
# The volume of a cylinder

The volume of the cylinder over a Riemannian manifold is the product of the length of the line with
the volume of the slice.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.volume_cylinder`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A parallelepiped in a product with the line. -/
theorem parallelepiped_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (u : Fin n → E) :
    parallelepiped (Fin.cons (1, 0) fun i => (0, u i) : Fin (n + 1) → ℝ × E) =
      Icc 0 1 ×ˢ parallelepiped u := by
  have h (c : Fin (n + 1) → ℝ) :
      ∑ i, c i • (Fin.cons (1, 0) fun i => (0, u i) : Fin (n + 1) → ℝ × E) i =
        (c 0, ∑ i, c i.succ • u i) := by
    rw [Fin.sum_univ_succ]
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  ext ⟨t, v⟩
  simp only [mem_parallelepiped_iff, mem_prod, h, Prod.ext_iff]
  constructor
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨⟨hc.1 0, hc.2 0⟩, fun i => c i.succ, ⟨fun i => hc.1 i.succ, fun i => hc.2 i.succ⟩, rfl⟩
  · rintro ⟨ht, c, hc, rfl⟩
    exact ⟨Fin.cons t c, ⟨fun i => Fin.cases ht.1 hc.1 i, fun i => Fin.cases ht.2 hc.2 i⟩, rfl, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SecondCountableTopology N] {n : ℕ}
  (T : MetricFrame I N n)

namespace MetricFrame

/-- The volume of the cylinder over the domain of a chart. -/
theorem volume_cylinder_apply (c : N) {s : Set (ℝ × N)} (hs : MeasurableSet s)
    (hsub : s ⊆ univ ×ˢ (chartAt H c).source) :
    T.cylinder.volume s = (Measure.prod MeasureTheory.volume T.volume) s := by
  have hS := measurableSet_extChartAt_target_inter_preimage (I := 𝓘(ℝ, ℝ).prod I) ((0 : ℝ), c) hs
  have h0 (t : ℝ) : t ∈ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).target ∧
      t ∈ (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)).source := by
    rw [extChartAt_model_space_eq_id]
    exact ⟨mem_univ t, mem_univ t⟩
  have hp (p : ℝ × E) : p ∈ (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), c)).target ↔
      p.2 ∈ (extChartAt I c).target := by
    rw [extChartAt_prod]
    exact and_iff_right (h0 p.1).1
  have hp' (p : ℝ × E) : (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), c)).symm p =
      (p.1, (extChartAt I c).symm p.2) := by
    rw [extChartAt_prod]
    rfl
  rw [frameVolume_apply_of_subset _ ((0 : ℝ), c) hs (by simpa [chartAt_self_eq] using hsub),
    chartVolume_apply _ _ hs]
  set S := (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), c)).target ∩
    (extChartAt (𝓘(ℝ, ℝ).prod I) ((0 : ℝ), c)).symm ⁻¹' s
  set μ := (finBasis ℝ E).addHaar
  set ν := (finBasis ℝ (ℝ × E)).addHaar
  set μ' : Measure (ℝ × E) := Measure.prod MeasureTheory.volume μ
  let u (y : E) (i : Fin n) : E := tangentCoordChange I ((extChartAt I c).symm y) c
    ((extChartAt I c).symm y) (T.frame i ((extChartAt I c).symm y))
  let b (p : ℝ × E) : Fin (n + 1) → ℝ × E := Fin.cons (1, 0) fun i => (0, u p.2 i)
  calc ∫⁻ p in S, chartDensity T.cylinder.frame ((0 : ℝ), c) p ∂ν
      = ∫⁻ p in S, (ν (parallelepiped (b p)))⁻¹ ∂ν := by
        refine setLIntegral_congr_fun hS fun p h => ?_
        refine congrArg (fun v => (ν (parallelepiped v))⁻¹) (funext fun i => ?_)
        have h1 := (extChartAt I c).map_target ((hp p).1 h.1)
        rw [hp' p]
        refine (congrArg (fun A : ℝ × E →L[ℝ] ℝ × E => A
          (cylinderFrame T.frame i (p.1, (extChartAt I c).symm p.2))) (tangentCoordChange_prod
          (p := (p.1, (extChartAt I c).symm p.2)) (q := ((0 : ℝ), c))
          (z := (p.1, (extChartAt I c).symm p.2)) (I := 𝓘(ℝ, ℝ)) (J := I)
          ⟨mem_extChartAt_source _, (h0 p.1).2⟩ ⟨mem_extChartAt_source _, h1⟩)).trans ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Prod.ext (tangentCoordChange_self (I := 𝓘(ℝ, ℝ)) (x := p.1) (z := p.1)
            (mem_extChartAt_source _)) (map_zero (tangentCoordChange I
              ((extChartAt I c).symm p.2) c ((extChartAt I c).symm p.2)))
        · exact Prod.ext (map_zero (tangentCoordChange 𝓘(ℝ, ℝ) p.1 0 p.1)) rfl
    _ = ∫⁻ p in S, (μ' (parallelepiped (b p)))⁻¹ ∂μ' := by
        rw [← withDensity_apply _ hS, ← withDensity_apply _ hS]
        exact congrArg (fun m : Measure (ℝ × E) => m S)
          (withDensity_inv_parallelepiped_eq μ' ν fun i p => b p i)
    _ = ∫⁻ p in S, chartDensity T.frame c p.2 ∂μ' := by
        refine setLIntegral_congr_fun hS fun p _ => ?_
        rw [parallelepiped_cons, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          one_mul]
        rfl
    _ = (Measure.prod MeasureTheory.volume T.volume) s := by
        have hdens : AEMeasurable (fun p : ℝ × E => chartDensity T.frame c p.2) (μ'.restrict S) :=
          ((T.continuousOn_chartDensity c).comp continuousOn_snd
            fun p h => (hp p).1 h.1).aemeasurable hS
        rw [← lintegral_indicator hS, lintegral_prod _ ((aemeasurable_indicator_iff hS).2 hdens),
          Measure.prod_apply hs]
        refine lintegral_congr fun t => ?_
        have hst : MeasurableSet (Prod.mk t ⁻¹' s) := measurable_prodMk_left hs
        rw [frameVolume_apply_of_subset _ c hst fun y hy => (hsub hy).2, chartVolume_apply _ c hst,
          ← lintegral_indicator (measurableSet_extChartAt_target_inter_preimage c hst)]
        refine lintegral_congr fun y => ?_
        classical
        simp only [indicator_apply]
        refine if_congr (and_congr (hp (t, y)) ?_) rfl rfl
        rw [mem_preimage, hp']
        rfl

/-- **The volume of the cylinder** is the product of the length of the line with the volume of the
slice. -/
theorem volume_cylinder : T.cylinder.volume = Measure.prod MeasureTheory.volume T.volume := by
  obtain ⟨K, hK, hKu⟩ :=
    TopologicalSpace.countable_cover_nhds fun c : N => chart_source_mem_nhds H c
  have h : ⋃ c ∈ K, (univ : Set ℝ) ×ˢ (chartAt H c).source = univ := by
    refine eq_univ_of_forall fun p => ?_
    have := hKu ▸ mem_univ p.2
    simpa using this
  refine (Measure.ext_iff_of_biUnion_eq_univ hK h).2 fun c _ => Measure.ext fun s hs => ?_
  have hc : MeasurableSet ((univ : Set ℝ) ×ˢ (chartAt H c).source) :=
    MeasurableSet.univ.prod (chartAt H c).open_source.measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  exact T.volume_cylinder_apply c (hs.inter hc) inter_subset_right

end MetricFrame

end FurtherProofs.InstantonKnot
