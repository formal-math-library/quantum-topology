/-
Linear maps between the fibres of two bundles over orbifolds are measurable.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections

/-!
# Measurable maps between the fibres over orbifolds

Smooth linear maps between the fibres of two bundles over orbifolds are measurable, although the
fibres are identified with one space without continuity: they carry smooth sections, which are dense
in the square integrable ones, to smooth sections.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.aestronglyMeasurable`
-/

open scoped ENNReal NNReal Topology
open Set MeasureTheory Filter Module

namespace FurtherProofs.Orbifold.MetricBundle.IsFibreMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  [MeasurableSpace X'] [BorelSpace X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F : MetricBundle T V}
  {F' : MetricBundle T' V'} {j : OpenPartialHomeomorph X' X} {P : X' → V →L[ℝ] V'}
  (h : F'.IsFibreMap F j P) (hs : j.source = univ)
  (hj : Measure.QuasiMeasurePreserving j T'.volume T.volume)
include h hs hj

/-- Square integrable sections are carried to measurable ones. -/
private theorem aestronglyMeasurable_apply [I.Boundaryless] [I'.Boundaryless] [T2Space X]
    (f : Lp V 2 T.volume) : AEStronglyMeasurable (fun x => P x (f (j x))) T'.volume := by
  have h1 : IsClosed {f : Lp V 2 T.volume |
      AEStronglyMeasurable (fun x => P x (f (j x))) T'.volume} := by
    refine isSeqClosed_iff_isClosed.1 fun u f hu hf => ?_
    obtain ⟨a, -, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m => hu (a m)) ?_
    filter_upwards [hj.ae ha] with x hx using ((P x).continuous.tendsto _).comp hx
  refine F.denseRange_jetValue.induction_on (p := fun f : Lp V 2 T.volume =>
    AEStronglyMeasurable (fun x => P x (f (j x))) T'.volume) f h1 fun J => ?_
  refine jets_induction (P := fun J => AEStronglyMeasurable
    (fun x => P x (F.jetValue J (j x))) T'.volume) (h1.preimage F.jetValue.continuous)
      (fun J w _ hJ => ?_) J
  have h2 : F'.IsSmooth fun x => P x (w (j x)) :=
    isSmooth_iff.2 fun x => h.isSmoothAt (hs ▸ mem_univ x) (hJ.isSmooth.isSmoothAt _)
  refine h2.stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [hj.ae hJ.fst_ae_eq] with x hx using congrArg (P x) hx.symm

/-- **Smooth linear maps between the fibres are measurable.** -/
theorem aestronglyMeasurable [I.Boundaryless] [I'.Boundaryless] [T2Space X] :
    AEStronglyMeasurable P T'.volume := by
  have := OrbifoldSpace.secondCountableTopology_quotient I X
  obtain ⟨g, hg, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite T.volume one_ne_zero
  have h1 : MemLp (fun y => √(g y)) 2 T.volume := by
    have h2 : Measurable fun y => (g y : ℝ) := hgm.coe_nnreal_real
    refine (memLp_two_iff_integrable_sq h2.sqrt.aestronglyMeasurable).2 ?_
    simp only [Real.sq_sqrt NNReal.zero_le_coe]
    refine ⟨h2.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral] using hgi.trans ENNReal.one_lt_top
  have h2 (v : V) : AEStronglyMeasurable (fun x => P x v) T'.volume := by
    have h3 : MemLp (fun y => √(g y) • v) 2 T.volume :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' h1
    have h4 := h1.1.comp_quasiMeasurePreserving hj
    refine (h4.inv₀.smul (h.aestronglyMeasurable_apply hs hj (h3.toLp _))).congr ?_
    filter_upwards [hj.ae h3.coeFn_toLp] with x hx
    have h5 : √(g (j x)) ≠ 0 := (Real.sqrt_pos.2 (hg (j x))).ne'
    simp [hx, h5]
  set b := finBasis ℝ V
  have h3 : P = fun x => ∑ i, ((b.coord i).toContinuousLinearMap).smulRight (P x (b i)) :=
    funext fun x => ContinuousLinearMap.ext fun v => by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      simp
  rw [h3]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (ContinuousLinearMap.smulRightL ℝ V V'
    (b.coord i).toContinuousLinearMap).continuous.comp_aestronglyMeasurable (h2 _)

end FurtherProofs.Orbifold.MetricBundle.IsFibreMap
