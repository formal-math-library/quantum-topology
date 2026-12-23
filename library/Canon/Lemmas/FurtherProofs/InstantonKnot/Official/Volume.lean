/-
The volume of a bifold metric in a chart.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Frame

/-!
# The volume in a chart

On a manifold without singular set the Riemannian volume of a bifold metric has the root of
the determinant of the Gram matrix for its density in each chart.

## Main result

* `FurtherProofs.InstantonKnot.Official.map_withDensity_chart`: the volume in a chart.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {n : ℕ}
  {A : BifoldAtlas n I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- The volume of the parallelepiped of an orthonormal frame in the coordinates of a chart. -/
private theorem volume_parallelepiped_coordinates {i : A.Index} {p : M}
    (hp : p ∈ A.chart i '' A.domain i) : volume (parallelepiped fun j =>
      coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p)) =
        (ENNReal.ofReal √(g.gram i (inv A i p)).det)⁻¹ := by
  set x := inv A i p
  have hx : x ∈ A.domain i := (inv_spec hp).1
  obtain ⟨hP, hPG⟩ := (exists_root g i).choose_spec.2 x hx
  have hG := (g.posDef_gram i x hx).det_pos
  set k := (frameCover (I := I) g ho hA).first p
  obtain ⟨R, hR, hRk⟩ := exists_turn_chartFrame (I := I) g ho hA k.1 i
    ((frameCover (I := I) g ho hA).mem_source_first p) hp
  have h1 (j : Fin n) : coordinates A i p ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) =
      ∑ b, R j b • column g i b x := by
    refine (congrArg (coordinates A i p) (hRk j)).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_smul _ _ _).trans (congrArg _ ?_)))
    exact coordinates_chartFrame g (hA i) hp b
  set B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h2 : B.toMatrix (fun j => ∑ b, R j b • column g i b x) = root g i x * Rᵀ := by
    ext μ j
    simp [B, Basis.toMatrix_apply, Matrix.mul_apply, column, mul_comm]
  simp only [h1]
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume, Measure.addHaar_parallelepiped,
    Basis.det_apply, h2, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, mul_one,
    ← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hG), ← Real.sqrt_inv]
  have h3 : (root g i x).det ^ 2 = ((g.gram i x).det)⁻¹ := by
    rw [sq, ← Matrix.det_mul]
    refine (congrArg Matrix.det hPG).trans ?_
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [← h3, Real.sqrt_sq_eq_abs]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The volume in a chart.** -/
theorem map_withDensity_chart [BoundarylessManifold I M] (i : A.Index) :
    Measure.map (A.chart i) ((volume.restrict (A.domain i)).withDensity fun x =>
      ENNReal.ofReal (√(g.gram i x).det)) =
        (frameCover (I := I) g ho hA).toMetricFrame.volume.restrict (A.chart i '' A.domain i) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set D := A.domain i
  set f := A.chart i
  have hD : MeasurableSet D := (A.isOpen_domain i).measurableSet
  have hinj : InjOn f D := injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx
  have hf {x : Coord n} (hx : x ∈ D) : MDifferentiableAt 𝓘(ℝ, Coord n) I f x :=
    (A.contMDiffAt_chart i _ hx (isFree_of_mem_domain hx)).mdifferentiableAt (by simp)
  obtain hD0 | ⟨x₀, hx₀⟩ := D.eq_empty_or_nonempty
  · simp [hD0]
  obtain ⟨L₀, -⟩ := exists_equiv_coordinates (I := I) (hA i) (mem_image_of_mem f hx₀)
  have L₁ : E ≃L[ℝ] Coord n := L₀
  have hE : finrank ℝ E = n := L₁.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  set b : Basis (Fin n) ℝ E := (finBasis ℝ E).reindex (finCongr hE)
  set L : Coord n ≃L[ℝ] E :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b (Equiv.refl _)).toContinuousLinearEquiv
  have hL : Measure.map L volume = (finBasis ℝ E).addHaar := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume, Basis.map_addHaar,
      ← (finBasis ℝ E).addHaar_reindex (finCongr hE)]
    refine congrArg Basis.addHaar (Basis.eq_of_apply_eq fun j => ?_)
    exact ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv_apply j b (Equiv.refl _))
  -- the sets of the charts of the manifold
  obtain ⟨t, htc, -, ht⟩ := isLindelof_univ.elim_nhds_subcover (fun c : M => (chartAt H c).source)
    fun c _ => (chartAt H c).open_source.mem_nhds (mem_chart_source H c)
  have := htc.to_subtype
  refine Measure.ext_of_iUnion_eq_univ (s := fun c : t => (chartAt H c.1).source)
    (univ_subset_iff.1 (ht.trans (iUnion₂_subset fun c hc =>
      subset_iUnion (fun c : t => (chartAt H c.1).source) ⟨c, hc⟩))) fun c =>
        Measure.ext fun r hr => ?_
  have hS : MeasurableSet (chartAt H c.1).source := (chartAt H c.1).open_source.measurableSet
  have hfc : ContinuousOn f D := fun x hx => (hf hx).continuousAt.continuousWithinAt
  have hm : AEMeasurable f ((volume.restrict D).withDensity fun x =>
      ENNReal.ofReal (√(g.gram i x).det)) :=
    (hfc.aemeasurable hD).mono_ac (withDensity_absolutelyContinuous _ _)
  set s := D ∩ f ⁻¹' (r ∩ (chartAt H c.1).source) with hs
  have hsm : MeasurableSet s := by
    have h := hD.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hfc).measurable
      (hr.inter hS))
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h
  have hd {x : Coord n} (hx : x ∈ D) : MDifferentiableAt 𝓘(ℝ, E) I (f ∘ L.symm) (L x) := by
    refine MDifferentiableAt.comp (L x) (I' := 𝓘(ℝ, Coord n)) ?_
      L.symm.differentiableAt.mdifferentiableAt
    rw [L.symm_apply_apply]
    exact hf hx
  have himage : (f ∘ L.symm) '' (L.symm ⁻¹' s) = r ∩ (chartAt H c.1).source ∩ f '' D := by
    rw [image_comp, image_preimage_eq _ L.symm.surjective, hs, inter_comm D, image_preimage_inter]
  rw [Measure.restrict_apply hr, Measure.restrict_apply hr,
    Measure.map_apply_of_aemeasurable hm (hr.inter hS), withDensity_apply',
    Measure.restrict_restrict' hD, inter_comm, ← hs, Measure.restrict_apply (hr.inter hS), ← himage,
    frameVolume_image_eq_lintegral T.frame c.1 (L.symm.continuous.measurable hsm) ?_ ?_ ?_ ?_, ← hL]
  · let ψ : Coord n ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
    have h4 : (Measure.map L volume).restrict (L.symm ⁻¹' s) =
        Measure.map ψ (volume.restrict s) := by
      refine (ψ.restrict_map volume (L.symm ⁻¹' s)).trans ?_
      exact congrArg (fun s => Measure.map ψ (volume.restrict s))
        (L.toEquiv.preimage_symm_preimage _)
    rw [h4, lintegral_map_equiv]
    refine setLIntegral_congr_fun hsm fun x hx => ?_
    have hp : f x ∈ f '' D := mem_image_of_mem f hx.1
    have hi : inv A i (f x) = x := inv_chart hinj hx.1
    obtain ⟨K, hK, hK'⟩ := exists_equiv_coordinates (I := I) (hA i) hp
    have hfL : (f ∘ L.symm) (L x) = f x := congrArg f (L.symm_apply_apply x)
    have h5 (w : E) : (mfderiv 𝓘(ℝ, E) I (f ∘ L.symm) (L x) w : E) = K.symm (L.symm w) := by
      have h6 := mfderiv_comp (I' := 𝓘(ℝ, Coord n)) (L x) (g := f) (f := L.symm) (by
        rw [L.symm_apply_apply]
        exact hf hx.1) L.symm.differentiableAt.mdifferentiableAt
      rw [h6, L.symm_apply_apply, mfderiv_eq_fderiv, L.symm.fderiv]
      refine Eq.trans ?_ (hK' (L.symm w)).symm
      rw [hi]
      rfl
    have h7 := abs_det_mul_chartDensity_eq (x₀ := c.1) T.frame (f := f ∘ L.symm) (t := L x)
      (by rw [hfL]; exact hx.2.2) (hd hx.1) ?_
      (fun j => L (coordinates A i (f x) (T.frame j (f x)))) fun j => ?_
    · refine Eq.trans ?_ h7.symm
      have h8 := (congrArg (ψ ⁻¹' ·) (image_parallelepiped (L : Coord n →ₗ[ℝ] E)
        fun j => coordinates A i (f x) (T.frame j (f x)))).symm.trans
          (preimage_image_eq _ L.injective)
      have h9 := volume_parallelepiped_coordinates (I := I) g ho hA hp
      rw [hi] at h9
      rw [← hL]
      refine Eq.trans ?_ (congrArg Inv.inv ((ψ.map_apply _).trans (congrArg volume h8))).symm
      rw [h9, inv_inv]
    · exact fun v w h => L.symm.injective (K.symm.injective ((h5 v).symm.trans (h.trans (h5 w))))
    · refine (congrArg (fun q => (T.frame j q : E)) hfL).trans (Eq.trans ?_ (h5 _).symm)
      rw [L.symm_apply_apply, ← hK]
      exact (K.symm_apply_apply _).symm
  · exact himage ▸ (hr.inter hS).inter
      (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).measurableSet
  · exact fun y hy z hz h => L.symm.injective (hinj hy.1 hz.1 h)
  · exact himage.trans_subset (inter_subset_left.trans inter_subset_right)
  · intro y hy
    have h := hd (x := L.symm y) hy.1
    rwa [L.apply_symm_apply] at h

end FurtherProofs.InstantonKnot.Official
