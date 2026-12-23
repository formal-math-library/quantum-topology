/-
Families of sections which are smooth in the mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ChartMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.ChartFrame

/-!
# Families which are smooth in the mean

Consider smooth sections of a metric bundle which depend on a parameter and whose derivatives are
bounded on compact sets, locally in the parameter.  If they depend smoothly on the parameter as
square-integrable sections, then they are a smooth family.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_of_contDiffOn_Lp`: the theorem.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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
  have hO := T.isOpen_chartDomain k c
  have h := contDiffOn_prod_of_isAddHaarMeasure (Module.finBasis ℝ E).addHaar hU hO
    (f := fun s => F.read k (f s) ∘ φ.symm) (fun s hs y hy =>
      (contDiffAt_comp_chart hy.1 ((hf s hs).contMDiffAt hy.2)).contDiffWithinAt)
    (fun s hs K hKO hK m => ?_) fun K hKO hK => ?_
  · have h1 : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞ (fun z : P × M => (z.1, φ z.2)) (s, c) :=
      contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp (s, c) contMDiffAt_snd)
    refine (((h.contDiffAt ((hU.prod hO).mem_nhds ⟨hs, T.mem_chartDomain hc⟩)).contMDiffAt.comp
      (s, c) h1).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := I) c)] with z hz
    exact congrArg (F.read k (f z.1)) (φ.left_inv hz).symm
  · obtain ⟨A, hA⟩ := F.exists_enorm_iteratedFDeriv_read_le hKO hK m
    obtain ⟨B, hB⟩ := hb s hs _ (hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono
      (hKO.trans inter_subset_left))) m
    refine ⟨A * B, ((hU.eventually_mem hs).and hB).mono fun s' ⟨hs', h⟩ y hy => ?_⟩
    exact enorm_le_coe.1 (((hA _ (hf s' hs') y hy m le_rfl).trans
      (mul_le_mul_right (h _ (mem_image_of_mem _ hy)) _)).trans_eq (ENNReal.coe_mul A B).symm)
  · have hKt := hKO.trans inter_subset_left
    obtain ⟨C, hC⟩ := T.exists_map_extChartAt_symm_le c hK hKt (Module.finBasis ℝ E).addHaar
    have h1 := ((continuousOn_extChartAt_symm (I := I) c).mono hKt).aemeasurable
      (μ := (Module.finBasis ℝ E).addHaar) hK.measurableSet
    obtain ⟨L, hL⟩ := F.exists_readLp k h1 hC
    exact ⟨fun s => L (G s), L.contDiff.comp_contDiffOn hG, fun s hs => (hL _).trans
      ((PropertyP.Interior.ae_comp_of_map_le h1 hC (hGf s hs)).mono fun y hy => congrArg _ hy)⟩

end FurtherProofs.InstantonKnot.MetricBundle
