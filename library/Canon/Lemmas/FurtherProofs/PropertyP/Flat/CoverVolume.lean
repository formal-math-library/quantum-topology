/-
Finite coverings of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The volume of a finite covering

Let `π` be a local diffeomorphism which carries the frame `e'` to the frame `e` and has `k` points
in each fibre.  Then `π` carries the volume of `e'` to `k` times the volume of `e`.

## Main results

* `FurtherProofs.PropertyP.exists_isFrameIdentification`: `π` is locally an identification.
* `FurtherProofs.PropertyP.map_frameVolume_eq_nsmul`: the volumes.
* `FurtherProofs.PropertyP.integral_comp_covering`: integrals.
-/

open scoped Manifold ContDiff ENNReal Topology
open Manifold MeasureTheory Module Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I' x}
  {π : N → M}

/-- A local diffeomorphism which carries one frame to the other is locally an identification. -/
theorem exists_isFrameIdentification (hπ : IsLocalDiffeomorph I' I ∞ π)
    (hf : ∀ x i, mfderiv I' I π x (e' i x) = e i (π x)) (x : N) :
    ∃ j : OpenPartialHomeomorph N M, IsFrameIdentification e' e j ∧ x ∈ j.source ∧
      EqOn π j j.source := by
  obtain ⟨Φ, hx, hΦ⟩ := hπ x
  refine ⟨Φ.toOpenPartialHomeomorph, ⟨Φ.contMDiffOn_toFun, Φ.contMDiffOn_invFun, fun y hy i => ?_⟩,
    hx, hΦ⟩
  have h1 : (mfderiv I' I π y : E →L[ℝ] E) = mfderiv I' I Φ.toOpenPartialHomeomorph y :=
    (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy)).mfderiv_eq
  exact (congrArg (fun L : E →L[ℝ] E => L (e' i y)) h1).symm.trans
    ((hf y i).trans (congrArg (fun z => (e i z : E)) (hΦ hy)))

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [Fintype ι]

/-- **The volume of a finite covering.** -/
theorem map_frameVolume_eq_nsmul (hπ : IsLocalDiffeomorph I' I ∞ π)
    (hf : ∀ x i, mfderiv I' I π x (e' i x) = e i (π x)) {k : ℕ} (hk : 0 < k)
    (hc : ∀ y, (π ⁻¹' {y}).ncard = k) :
    (frameVolume e').map π = (k : ℝ≥0∞) • frameVolume e := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨y₀⟩⟩
  · exact (Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm
  have : SecondCountableTopology H' := I'.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have hfin : ∀ y, (π ⁻¹' {y}).Finite := fun y => finite_of_ncard_pos (hk.trans_eq (hc y).symm)
  obtain ⟨x₀, -⟩ := nonempty_of_ncard_ne_zero (hc y₀ ▸ hk.ne')
  choose j hj hx hπj using exists_isFrameIdentification hπ hf
  obtain ⟨T, hT, hTW⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => (j x).source)
    fun x => (j x).open_source
  have huniv : ⋃ x ∈ T, (j x).source = univ := by
    rw [hTW]
    exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hx x⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (huniv ▸ mem_univ x₀)
    exact ⟨x, hx⟩
  obtain ⟨p, rfl⟩ := hT.exists_eq_range hTne
  set A := disjointed fun n => (j (p n)).source
  have hA : ∀ n, MeasurableSet (A n) :=
    MeasurableSet.disjointed fun n => (j (p n)).open_source.measurableSet
  have hAj : ∀ n, A n ⊆ (j (p n)).source := disjointed_subset _
  have hAu : ⋃ n, A n = univ := by
    rw [iUnion_disjointed]
    simpa using huniv
  have hA1 : ∀ x, ∑' n, (A n).indicator (1 : N → ℝ≥0∞) x = 1 := fun x => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAu ▸ mem_univ x)
    rw [tsum_eq_single n fun m hm => indicator_of_notMem
      (disjoint_left.1 (disjoint_disjointed _ hm.symm) hn) _, indicator_of_mem hn, Pi.one_apply]
  have hπm : Measurable π := hπ.contMDiff.continuous.measurable
  ext t ht
  set B : ℕ → Set N := fun n => A n ∩ π ⁻¹' t
  have hB : ∀ n, MeasurableSet (B n) := fun n => (hA n).inter (hπm ht)
  have hBj : ∀ n, B n ⊆ (j (p n)).source := fun n => inter_subset_left.trans (hAj n)
  have hS : ∀ n, MeasurableSet (j (p n) '' B n) := fun n =>
    (hj _).measurableSet_image (hB n) (hBj n)
  have h1 : ∀ y, ∑' n, (j (p n) '' B n).indicator (1 : M → ℝ≥0∞) y =
      t.indicator (fun _ => (k : ℝ≥0∞)) y := fun y => by
    by_cases hy : y ∈ t
    · have h2 : ∀ n, (j (p n) '' B n).indicator (1 : M → ℝ≥0∞) y =
          ∑ x ∈ (hfin y).toFinset, (A n).indicator 1 x := fun n => by
        by_cases hyn : y ∈ j (p n) '' B n
        · obtain ⟨x, hx, rfl⟩ := hyn
          rw [indicator_of_mem (mem_image_of_mem _ hx), Pi.one_apply, Finset.sum_eq_single x,
            indicator_of_mem hx.1, Pi.one_apply]
          · intro z hz hzx
            refine indicator_of_notMem (fun hzA =>
              hzx ((j (p n)).injOn (hAj n hzA) (hBj n hx) ?_)) _
            rw [← hπj _ (hAj n hzA)]
            simpa using hz
          · intro h
            exact absurd (by simpa using hπj _ (hBj n hx)) h
        · rw [indicator_of_notMem hyn, Finset.sum_eq_zero]
          intro z hz
          have hz' : π z = y := by simpa using hz
          refine indicator_of_notMem (fun hzA => hyn ⟨z, ⟨hzA, ?_⟩, ?_⟩) _
          · rwa [mem_preimage, hz']
          · rw [← hπj _ (hAj n hzA), hz']
      simp only [h2]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp only [hA1]
      rw [indicator_of_mem hy, Finset.sum_const, ← ncard_eq_toFinset_card _ (hfin y), hc, nsmul_one]
    · rw [indicator_of_notMem hy]
      refine ENNReal.tsum_eq_zero.2 fun n => indicator_of_notMem ?_ _
      rintro ⟨x, hx, rfl⟩
      exact hy (hπj _ (hBj n hx) ▸ hx.2)
  calc (frameVolume e').map π t = frameVolume e' (⋃ n, B n) := by
        rw [Measure.map_apply hπm ht, ← iUnion_inter, hAu, univ_inter]
    _ = ∑' n, frameVolume e (j (p n) '' B n) := by
        rw [measure_iUnion (fun m n h => ((disjoint_disjointed _ h).mono inter_subset_left
          inter_subset_left)) hB]
        exact tsum_congr fun n => ((hj _).frameVolume_image (hB n) (hBj n)).symm
    _ = ∫⁻ y, ∑' n, (j (p n) '' B n).indicator 1 y ∂frameVolume e := by
        rw [lintegral_tsum fun n => (measurable_one.indicator (hS n)).aemeasurable]
        exact tsum_congr fun n => (lintegral_indicator_one (hS n)).symm
    _ = ((k : ℝ≥0∞) • frameVolume e) t := by
        simp only [h1]
        rw [lintegral_indicator_const ht, Measure.smul_apply, smul_eq_mul]

/-- **Integrals over a finite covering.** -/
theorem integral_comp_covering {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hπ : IsLocalDiffeomorph I' I ∞ π) (hf : ∀ x i, mfderiv I' I π x (e' i x) = e i (π x)) {k : ℕ}
    (hk : 0 < k) (hc : ∀ y, (π ⁻¹' {y}).ncard = k) {f : M → V}
    (hfm : AEStronglyMeasurable f (frameVolume e)) :
    ∫ x, f (π x) ∂frameVolume e' = (k : ℝ) • ∫ y, f y ∂frameVolume e := by
  have h := map_frameVolume_eq_nsmul hπ hf hk hc
  rw [← integral_map hπ.contMDiff.continuous.measurable.aemeasurable, h, integral_smul_measure,
    ENNReal.toReal_natCast]
  rw [h]
  exact hfm.smul_measure _

end FurtherProofs.PropertyP
