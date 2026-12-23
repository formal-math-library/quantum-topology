/-
Integrals over the image of a local diffeomorphism.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameVolumeModel
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Integrals over the image of a local diffeomorphism

Let a local diffeomorphism map an open set of the model space to a manifold with a frame.  An
integral over the image of a compact set is at most the integral over the set against the inverse
of the determinant of the fields which go to the frame.

## Main results

* `FurtherProofs.PropertyP.setLIntegral_image_le`: the bound.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x}
  {c : E → N} {D K : Set E} {v : ι → E → E}

/-- The bound with the volume of the fields. -/
theorem setLIntegral_image_le_frameVolume (hD : IsOpen D)
    (hc : ∀ x ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ c x)
    (hv : ∀ x ∈ D, ∀ i, mfderiv 𝓘(ℝ, E) I c x (v i x) = e i (c x)) (hK : IsCompact K)
    (hKD : K ⊆ D) (φ : N → ℝ≥0∞) : ∫⁻ y in c '' K, φ y ∂frameVolume e ≤
      ∫⁻ x in K, φ (c x) ∂frameVolume (I := 𝓘(ℝ, E)) (M := E) v := by
  set ν := frameVolume (I := 𝓘(ℝ, E)) (M := E) v
  suffices h : ∃ U, MeasurableSet U ∧ K ⊆ U ∧ ∀ A ⊆ U, MeasurableSet A →
      ∫⁻ y in c '' A, φ y ∂frameVolume e ≤ ∫⁻ x in A, φ (c x) ∂ν by
    obtain ⟨U, -, hKU, hU⟩ := h
    exact hU K hKU hK.measurableSet
  refine hK.induction_on ⟨∅, .empty, subset_rfl, fun A hA _ => ?_⟩
    (fun S T hST ⟨U, hU, hTU, h⟩ => ⟨U, hU, hST.trans hTU, h⟩)
    (fun S T ⟨U, hU, hSU, h⟩ ⟨U', hU', hTU, h'⟩ =>
      ⟨U ∪ U', hU.union hU', union_subset_union hSU hTU, fun A hA hAm => ?_⟩) fun x hx => ?_
  · simp [subset_empty_iff.1 hA]
  · have h1 : A = A ∩ U ∪ A \ U := (inter_union_sdiff A U).symm
    calc ∫⁻ y in c '' A, φ y ∂frameVolume e
        ≤ ∫⁻ y in c '' (A ∩ U), φ y ∂frameVolume e + ∫⁻ y in c '' (A \ U), φ y ∂frameVolume e := by
          conv_lhs => rw [h1, image_union]
          exact lintegral_union_le _ _ _
      _ ≤ ∫⁻ x in A ∩ U, φ (c x) ∂ν + ∫⁻ x in A \ U, φ (c x) ∂ν :=
          add_le_add (h _ inter_subset_right (hAm.inter hU))
            (h' _ (fun y hy => (hA hy.1).resolve_left hy.2) (hAm.diff hU))
      _ = ∫⁻ x in A, φ (c x) ∂ν := lintegral_inter_add_sdiff _ _ hU
  · obtain ⟨Φ, hxΦ, hΦ⟩ := hc x (hKD hx)
    let j : OpenPartialHomeomorph E N := Φ.toOpenPartialHomeomorph.restrOpen D hD
    have hj : ∀ z ∈ j.source, c z = j z := fun z hz => hΦ hz.1
    have hjI : IsFrameIdentification (I' := 𝓘(ℝ, E)) v e j :=
      { contMDiffOn := Φ.contMDiffOn_toFun.mono fun z hz => hz.1
        contMDiffOn_symm := Φ.contMDiffOn_invFun.mono fun w hw => hw.1
        mfderiv_eq := fun z hz i => by
          have h1 : j =ᶠ[𝓝 z] c := by
            filter_upwards [j.open_source.mem_nhds hz] with y hy using (hj y hy).symm
          rw [h1.mfderiv_eq, ← hj z hz]
          exact hv z hz.2 i }
    refine ⟨j.source, mem_nhdsWithin_of_mem_nhds (j.open_source.mem_nhds ⟨hxΦ, hKD hx⟩), j.source,
      j.open_source.measurableSet, subset_rfl, fun A hA hAm => ?_⟩
    have h1 : c '' A = j '' A := image_congr fun z hz => hj z (hA hz)
    have h2 := hjI.measurableSet_image hAm hA
    have h3 : (frameVolume e).restrict (j '' A) = (ν.restrict A).map j := by
      have h4 := congrArg (fun μ => μ.restrict (j '' A)) hjI.map_restrict
      have h5 : j ⁻¹' (j '' A) ∩ j.source = A := Subset.antisymm
        (fun z ⟨⟨y, hy, hyz⟩, hz⟩ => j.injOn (hA hy) hz hyz ▸ hy)
        fun z hz => ⟨mem_image_of_mem j hz, hA hz⟩
      simp only [Measure.restrict_map_of_aemeasurable (hjI.aemeasurable _) h2,
        Measure.restrict_restrict h2, Measure.restrict_restrict' j.open_source.measurableSet, h5]
        at h4
      have h6 : j '' A ∩ j.target = j '' A :=
        inter_eq_left.2 (image_subset_iff.2 fun z hz => j.map_source (hA hz))
      exact (congrArg _ h6.symm).trans h4.symm
    rw [h1, h3]
    refine (lintegral_map_le _ _).trans_eq (setLIntegral_congr_fun hAm fun z hz => ?_)
    rw [hj z (hA hz)]

variable [DecidableEq ι]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_det (b : Basis ι ℝ E) (hv : ∀ i, ContinuousOn (v i) D) :
    ContinuousOn (fun x => b.det fun i => v i x) D := by
  simp only [Basis.det_apply]
  exact Continuous.comp_continuousOn (g := Matrix.det) continuous_id.matrix_det
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun k =>
      ((b.coord i).continuous_of_finiteDimensional).comp_continuousOn (hv k))

/-- **Integrals over the image.** -/
theorem setLIntegral_image_le (b : Basis ι ℝ E) (hD : IsOpen D)
    (hc : ∀ x ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ c x) (hvc : ∀ i, ContinuousOn (v i) D)
    (hv : ∀ x ∈ D, ∀ i, mfderiv 𝓘(ℝ, E) I c x (v i x) = e i (c x)) (hK : IsCompact K)
    (hKD : K ⊆ D) (φ : N → ℝ≥0∞) : ∫⁻ y in c '' K, φ y ∂frameVolume e ≤
      ∫⁻ x in K, (ENNReal.ofReal |b.det fun i => v i x|)⁻¹ * φ (c x) ∂b.addHaar := by
  refine (setLIntegral_image_le_frameVolume hD hc hv hK hKD φ).trans ?_
  set f : E → ℝ≥0∞ := fun x => (ENNReal.ofReal |b.det fun i => v i x|)⁻¹ with hf
  have h1 : (frameVolume (I := 𝓘(ℝ, E)) (M := E) v).restrict K =
      (b.addHaar.restrict K).withDensity f := by
    refine (congrArg (fun μ : Measure E => μ.restrict K)
      (frameVolume_vectorSpace b.addHaar (e := v))).trans ?_
    rw [restrict_withDensity hK.measurableSet]
    simp only [Measure.addHaar_parallelepiped b, hf]
  have hfm : AEMeasurable f (b.addHaar.restrict K) :=
    (((continuousOn_det b hvc).mono hKD).abs.aemeasurable hK.measurableSet).ennreal_ofReal.inv
  refine (congrArg (fun μ : Measure E => ∫⁻ x, φ (c x) ∂μ) h1).trans_le ?_
  rw [withDensity_congr_ae hfm.ae_eq_mk]
  refine (lintegral_withDensity_le_lintegral_mul _ hfm.measurable_mk _).trans_eq ?_
  exact lintegral_congr_ae (hfm.ae_eq_mk.mono fun x hx => congrArg (· * φ (c x)) hx.symm)

end FurtherProofs.PropertyP
