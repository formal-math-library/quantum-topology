/-
Sections of local class `L²_1` in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reading
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedApprox

/-!
# Sections of local class `L²_1` in a gauge

In a gauge a section of local class `L²_1` is a function of local class `L²_1` on a framed manifold,
the domain of the gauge.  So results on framed manifolds apply.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.read`: the reading of a section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP
  (ConvergesLocally convergesInMean_clm_apply convergesInMean_finsetSum)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : M → V} {k : T.Index}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Convergence on the domain of a gauge. -/
private theorem convergesLocally_comp_val [T2Space M] {u : ℕ → M → V}
    (h : ConvergesLocally 2 T.volume u f) (k : T.Index) :
    ConvergesLocally 2 (frameVolume (T.gaugeFrame k)) (fun m (x : T.piece k) => u m x)
      fun x => f x := fun K hK => by
  have hemb := T.measurableEmbedding_val k
  have hK' : IsCompact (Subtype.val '' K : Set M) := hK.image continuous_subtype_val
  have hmap : ((frameVolume (T.gaugeFrame k)).restrict K).map Subtype.val =
      T.volume.restrict (Subtype.val '' K) := by
    have h1 := hemb.restrict_map (frameVolume (T.gaugeFrame k)) (Subtype.val '' K)
    rw [preimage_image_eq _ Subtype.val_injective, T.map_frameVolume_gaugeFrame,
      Measure.restrict_restrict hK'.measurableSet, inter_eq_self_of_subset_left] at h1
    · exact h1.symm
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
  have hmem : ∀ {a : M → V}, MemLp a 2 (T.volume.restrict (Subtype.val '' K)) →
      MemLp (fun x : T.piece k => a x) 2 ((frameVolume (T.gaugeFrame k)).restrict K) :=
    fun {a} ha => by
      rw [← hmap] at ha
      exact hemb.memLp_map_measure_iff.1 ha
  obtain ⟨h1, h2, h3⟩ := h _ hK'
  refine ⟨fun m => hmem (h1 m), hmem h2, h3.congr fun m => ?_⟩
  rw [← hmap, hemb.eLpNorm_map_measure]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
/-- The rotations of the fibres are a measurable field. -/
private theorem stronglyMeasurable_turnField (F : MetricBundle T V) (k : T.Index) :
    StronglyMeasurable fun x => (F.turn k x : V →L[ℝ] V) := by
  let b := stdOrthonormalBasis ℝ V
  have h : (fun x => (F.turn k x : V →L[ℝ] V)) =
      fun x => ∑ j, (innerSL ℝ (b j)).smulRight (F.turn k x (b j)) := by
    funext x
    refine ContinuousLinearMap.ext fun p => ?_
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp [b.repr_apply_apply]
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ V V (innerSL ℝ (b j))).continuous.comp_stronglyMeasurable
      (F.stronglyMeasurable_turn k stronglyMeasurable_const)

/-- **A section of local class `L²_1` in a gauge.** -/
theorem IsLocalJet.read [T2Space M] {g : M → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet f g)
    (k : T.Index) : PropertyP.IsLocalJet (T.isLocalFrameOn_gaugeFrame k)
      (fun x : T.piece k => F.read k f x) fun i x =>
        ∑ j, T.turn k x i j • F.turn k x (g x j) - F.gaugeForm k i x (F.read k f x) := by
  have := isLocallyFiniteMeasure_frameVolume (T.isLocalFrameOn_gaugeFrame k)
  have := T.sigmaCompactSpace_piece k
  obtain ⟨w, hw, h1, h2⟩ := h
  set μ := frameVolume (T.gaugeFrame k)
  have hR : StronglyMeasurable fun x : T.piece k => (F.turn k x : V →L[ℝ] V) :=
    (stronglyMeasurable_turnField F k).comp_measurable measurable_subtype_coe
  have hR1 : ∀ x : M, ‖(F.turn k x : V →L[ℝ] V)‖ ≤ 1 := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simp
  have hf : ConvergesLocally 2 μ (fun m (x : T.piece k) => F.read k (w m) x)
      fun x => F.read k f x := fun K hK =>
    convergesInMean_clm_apply ENNReal.ofNat_ne_top (fun _ => hR.aestronglyMeasurable)
      (fun _ => ae_of_all _ fun x => hR1 x) (convergesLocally_comp_val h1 k K hK)
      (ae_of_all _ fun x => tendsto_const_nhds)
  have hg : ∀ i, ConvergesLocally 2 μ (fun m (x : T.piece k) =>
      ∑ j, T.turn k x i j • F.turn k x (F.deriv j (w m) x) - F.gaugeForm k i x (F.read k (w m) x))
      fun x => ∑ j, T.turn k x i j • F.turn k x (g x j) - F.gaugeForm k i x (F.read k f x) :=
    fun i K hK => by
      have hT : ∀ j, Measurable fun x : T.piece k => T.turn k x i j := fun j => by
        have h3 := T.measurable_turn k i j
        rw [← BorelSpace.measurable_eq (α := M)] at h3
        exact h3.comp measurable_subtype_coe
      have hB : Continuous fun x : T.piece k => F.gaugeForm k i x :=
        (F.continuousOn_gaugeForm k i).comp_continuous continuous_subtype_val fun x => x.2
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
      have h3 := convergesInMean_finsetSum Finset.univ fun j => convergesInMean_clm_apply
        ENNReal.ofNat_ne_top (p := 2) (L := fun _ (x : T.piece k) =>
          T.turn k x i j • (F.turn k x : V →L[ℝ] V))
        (fun _ => ((hT j).stronglyMeasurable.smul hR).aestronglyMeasurable) (C := 1)
        (fun _ => ae_of_all _ fun x => by
          rw [norm_smul]
          exact mul_le_one₀ (T.abs_turn_le_one k x i j) (norm_nonneg _) (hR1 x))
        (convergesLocally_comp_val (h2 j) k K hK) (ae_of_all _ fun x => tendsto_const_nhds)
      have h4 := convergesInMean_clm_apply ENNReal.ofNat_ne_top (p := 2)
        (L := fun _ (x : T.piece k) => -F.gaugeForm k i x)
        (fun _ => hB.neg.aestronglyMeasurable) (C := C)
        (fun _ => (ae_restrict_mem hK.measurableSet).mono fun x hx => by
          rw [norm_neg]
          exact hC x hx) (hf K hK) (ae_of_all _ fun x => tendsto_const_nhds)
      refine (h3.add h4).congr (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;>
        simp [sub_eq_add_neg]
  refine ⟨fun K hK => (hf K hK).2.1, fun i K hK => (hg i K hK).2.1, fun i =>
    PropertyP.isWeakFrameDeriv_of_convergesLocally (fun m => ?_) hf.of_two (hg i).of_two⟩
  have h3 : ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k (w m) x :=
    (hw m k).comp_contMDiff contMDiff_subtype_val fun x => x.2
  exact (isWeakFrameDeriv_frameDeriv _ i (h3.of_le (by simp))).congr (ae_eq_refl _)
    (ae_of_all _ fun x => frameDeriv_read ((hw m).isDiffAt x) i)

end FurtherProofs.InstantonKnot.MetricBundle
