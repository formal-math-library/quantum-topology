/-
Families of sections over an orbifold which are smooth in the mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MeanFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChartMean
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Families which are smooth in the mean

Consider smooth sections of a metric bundle which depend on a parameter and whose derivatives are
bounded on compact sets, locally in the parameter.  If they depend smoothly on the parameter as
square-integrable sections, then they are a smooth family.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isSmoothFamily_of_contDiffOn_Lp`: the theorem.
-/

open scoped ContDiff NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace
open InstantonKnot (contDiffAt_comp_chart contDiffOn_prod_of_isAddHaarMeasure)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Families which are smooth in the mean** are smooth if their derivatives are bounded on compact
sets, locally in the parameter. -/
theorem isSmoothFamily_of_contDiffOn_Lp (F : MetricBundle T V) {U : Set P} (hU : IsOpen U)
    {f : P → M → V} (hf : ∀ s ∈ U, F.IsSmooth (f s))
    (hb : ∀ s ∈ U, ∀ K, IsCompact K → ∀ m, ∃ C : ℝ≥0, ∀ᶠ s' in 𝓝 s, ∀ x ∈ K,
      F.orderSize m (f s') x ≤ C) {G : P → Lp V 2 T.volume} (hG : ContDiffOn ℝ ∞ G U)
    (hGf : ∀ s ∈ U, G s =ᵐ[T.volume] f s) : F.IsSmoothFamily U f := by
  rintro k ⟨s, c⟩ ⟨hs, hc⟩
  set φ := extChartAt I c
  have hO := T.cover.isOpen_chartDomain k c
  have h := contDiffOn_prod_of_isAddHaarMeasure (Module.finBasis ℝ E).addHaar hU hO
    (f := fun s => F.cover.read k (f s ∘ proj) ∘ φ.symm) (fun s hs y hy =>
      (contDiffAt_comp_chart hy.1 (InstantonKnot.MetricBundle.IsSmooth.contMDiffAt (hf s hs)
        hy.2)).contDiffWithinAt)
    (fun s hs K hKO hK m => ?_) fun K hKO hK => ?_
  · have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞ (fun z : P × Cover I M => (z.1, φ z.2))
        (s, c) :=
      contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp (s, c) contMDiffAt_snd)
    have h2 := h.contDiffAt (x := (s, φ c))
      ((hU.prod hO).mem_nhds ⟨hs, T.cover.mem_chartDomain hc⟩)
    refine ((h2.contMDiffAt.comp (s, c) h1).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) c)] with z hz
    exact congrArg (F.cover.read k (f z.1 ∘ proj)) (φ.left_inv hz).symm
  · obtain ⟨A, hA⟩ := F.cover.exists_enorm_iteratedFDeriv_read_le hKO hK m
    obtain ⟨B, hB⟩ := hb s hs _ ((hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono
      (hKO.trans inter_subset_left))).image continuous_proj) m
    refine ⟨A * B, ((hU.eventually_mem hs).and hB).mono fun s' ⟨hs', h⟩ y hy => ?_⟩
    refine enorm_le_coe.1 (((hA _ (hf s' hs') y hy m le_rfl).trans
      (mul_le_mul_right ?_ _)).trans_eq (ENNReal.coe_mul A B).symm)
    exact (IsSmooth.orderSize_proj (hf s' hs') m _).ge.trans
      (h _ (mem_image_of_mem _ (mem_image_of_mem _ hy)))
  · have hKt := hKO.trans inter_subset_left
    obtain ⟨C, hC⟩ := T.exists_map_extChartAt_symm_le c hK hKt (Module.finBasis ℝ E).addHaar
    have h1 := ((continuousOn_extChartAt_symm (I := I) c).mono hKt).aemeasurable
      (μ := (Module.finBasis ℝ E).addHaar) hK.measurableSet
    obtain ⟨L, hL⟩ := F.exists_readLp k h1 hC
    exact ⟨fun s => L (G s), L.contDiff.comp_contDiffOn hG, fun s hs => (hL _).trans
      ((PropertyP.Interior.ae_comp_of_map_le (continuous_proj.measurable.comp_aemeasurable h1) hC
        (hGf s hs)).mono fun y hy => congrArg _ hy)⟩

end FurtherProofs.Orbifold.MetricBundle
