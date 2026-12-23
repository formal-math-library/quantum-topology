/-
The density of the volume in a box is a determinant.
-/
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxExistence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The density of the volume in a box

In a box of a smooth map to a Riemannian manifold the volume has a density.  It is the absolute
value of the determinant of the differential, in a basis of volume one and an orthonormal frame.  So
an open set on which the map is injective, with injective differentials, is itself a box.

## Main results

* `FurtherProofs.InstantonKnot.Box.density_eq`.
* `FurtherProofs.InstantonKnot.exists_box_of_injOn`.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P] [FiniteDimensional ℝ P]
  [BorelSpace P] [(volume : Measure P).IsAddHaarMeasure] [T2Space N]
  {T : MetricFrame I N n} {q : P → N}

namespace Box

variable (b : Box T q)

omit [FiniteDimensional ℝ P] [BorelSpace P] [(volume : Measure P).IsAddHaarMeasure] [T2Space N] in
/-- The map is injective on a box. -/
theorem injOn : InjOn q b.map.source := b.map.injOn.congr b.eqOn

/-- The volume of the image of a part of a box. -/
theorem volume_image_eq {s : Set P} (hs : MeasurableSet s) (hb : s ⊆ b.map.source) :
    T.volume (q '' s) = ∫⁻ y in s, ENNReal.ofReal (b.density y) := by
  have hi : InjOn b.map s := b.map.injOn.mono hb
  have hm : MeasurableSet (b.map '' s) := hs.image_of_continuousOn_injOn
    (b.map.contMDiffOn.continuousOn.mono hb) hi
  have hsub : b.map '' s ⊆ b.map.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact b.map.map_source (hb hy)
  have h1 : b.map ⁻¹' (b.map '' s) ∩ b.map.source = s := by
    ext y
    refine ⟨fun ⟨⟨z, hz, h⟩, hy⟩ => b.map.injOn (hb hz) hy h ▸ hz, fun hy => ⟨⟨y, hy, rfl⟩, hb hy⟩⟩
  have hb0 : MeasurableSet b.map.source := b.map.open_source.measurableSet
  have ha : AEMeasurable b.map ((volume.restrict b.map.source).withDensity fun p =>
      ENNReal.ofReal (b.density p)) :=
    (b.map.contMDiffOn.continuousOn.aemeasurable hb0).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← (b.eqOn.mono hb).image_eq, ← Measure.restrict_eq_self _ hsub, ← b.map_withDensity,
    Measure.map_apply_of_aemeasurable ha hm, withDensity_apply', Measure.restrict_restrict' hb0, h1]

/-- The density is determined by the volumes of the images. -/
theorem eqOn_density {O : Set P} (hO : IsOpen O) (hb : O ⊆ b.map.source) {F : P → ℝ}
    (hF : ContinuousOn F O) (hF0 : ∀ y ∈ O, 0 ≤ F y) (h : ∀ s ⊆ O, MeasurableSet s →
      T.volume (q '' s) = ∫⁻ y in s, ENNReal.ofReal (F y)) : EqOn b.density F O := by
  have hc := b.contDiffOn_density.continuousOn.mono hb
  have h1 : (fun y => ENNReal.ofReal (b.density y)) =ᵐ[volume.restrict O]
      fun y => ENNReal.ofReal (F y) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (ENNReal.measurable_ofReal.comp_aemeasurable (hc.aemeasurable hO.measurableSet))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hF.aemeasurable hO.measurableSet))
      fun s hs _ => ?_
    have hsO := hs.inter hO.measurableSet
    rw [Measure.restrict_restrict hs, ← b.volume_image_eq hsO (inter_subset_right.trans hb),
      h _ inter_subset_right hsO]
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hO hc hF
  filter_upwards [h1, ae_restrict_mem hO.measurableSet] with y hy hyO
  exact (ENNReal.ofReal_eq_ofReal_iff (b.density_pos y (hb hyO)).le (hF0 y hyO)).1 hy

end Box

variable [BoundarylessManifold I N] (hq : ContMDiff 𝓘(ℝ, P) I ∞ q)
include hq

/-- **The density of the volume** in a box. -/
theorem Box.density_eq (b : Box T q) (β : Basis (Fin n) ℝ P) (hβ : volume (parallelepiped β) = 1)
    {p : P} (hp : p ∈ b.map.source) {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i, mfderiv 𝓘(ℝ, P) I q p (β i) = ∑ j, c i j • T.frame j (q p)) :
    b.density p = |c.det| := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B : Basis (Fin n) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index (q p))
  -- the model space as a copy of `P`
  let L : P ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    ((finrank_eq_card_basis β).trans (finrank_eq_card_basis B).symm)
  have := L.isAddHaarMeasure_map (volume : Measure P)
  set μ := (finBasis ℝ E).addHaar
  set k := Measure.addHaarScalarFactor μ (Measure.map L volume)
  have hk : 0 < k := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hμ : μ = (k : ℝ≥0∞) • Measure.map L volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hLm : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  set f : E → N := q ∘ L.symm
  have hf : ContMDiff 𝓘(ℝ, E) I ∞ f := hq.comp L.symm.contDiff.contMDiff
  have hfL (y : P) : f (L y) = q y := congrArg q (L.symm_apply_apply y)
  set O := b.map.source ∩ q ⁻¹' (extChartAt I (q p)).source
  have hO : IsOpen O :=
    b.map.open_source.inter ((isOpen_extChartAt_source (q p)).preimage hq.continuous)
  have hpO : p ∈ O := ⟨hp, mem_extChartAt_source (q p)⟩
  -- the density in the chart
  let F (y : P) : ℝ := k * (|(fderiv ℝ (extChartAt I (q p) ∘ f) (L y)).det| *
    (chartDensity T.frame (q p) (extChartAt I (q p) (q y))).toReal)
  have hF : ContinuousOn F O := fun y hy => by
    have h1 : ContDiffAt ℝ ∞ (extChartAt I (q p) ∘ f) (L y) := by
      refine ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt' (n := ∞) ?_).comp _ hf.contMDiffAt)
      rw [hfL, ← extChartAt_source I]
      exact hy.2
    refine ContinuousAt.continuousWithinAt (continuousAt_const.mul (ContinuousAt.mul ?_ ?_))
    · exact ((contDiffAt_det_fderiv h1).continuousAt.comp' L.continuous.continuousAt).abs
    · exact ContinuousAt.comp (g := fun z => (chartDensity T.frame (q p) z).toReal)
        (f := fun y => extChartAt I (q p) (q y))
        ((T.contDiffOn_toReal_chartDensity (q p)).continuousOn.continuousAt
          ((isOpen_extChartAt_target_of_boundaryless (q p)).mem_nhds
            ((extChartAt I (q p)).map_source hy.2)))
        ((continuousAt_extChartAt' hy.2).comp' hq.continuous.continuousAt)
  have hF0 : ∀ y, 0 ≤ F y := fun y =>
    mul_nonneg k.coe_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  have hFo : ∀ y ∈ O, ENNReal.ofReal (F y) = k * (ENNReal.ofReal
      |(fderiv ℝ (extChartAt I (q p) ∘ f) (L y)).det| *
        chartDensity T.frame (q p) (extChartAt I (q p) (f (L y)))) := fun y hy => by
    rw [ENNReal.ofReal_mul k.coe_nonneg, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_coe_nnreal, hfL, ENNReal.ofReal_toReal
        (T.chartDensity_ne_top _ ((extChartAt I (q p)).map_source hy.2))]
  rw [b.eqOn_density hO inter_subset_left hF (fun y _ => hF0 y) (fun s hsO hs => ?_) hpO]
  · -- the frame comes from vectors `w` of `P`
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ q p := ⟨b.map, hp, fun y hy => (b.eqOn hy).symm⟩
    let A : P ≃L[ℝ] E := hloc.mfderivToContinuousLinearEquiv (by simp)
    set w : Fin n → P := fun i => A.symm (T.frame i (q p))
    have hw : ∀ i, β i = ∑ j, c i j • w j := fun i =>
      (A.symm_apply_eq.2 (hc i).symm).symm.trans ((map_sum A.symm _ _).trans
        (Finset.sum_congr rfl fun j _ => map_smul A.symm _ _))
    have hdet : c.det * β.det w = 1 := by
      have h1 : c * (β.toMatrix w).transpose = 1 := by
        ext i a
        have h2 := congrArg (fun v => β.repr v a) (hw i)
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Basis.repr_self] at h2
        rw [Matrix.mul_apply, Matrix.one_apply]
        simpa [Basis.toMatrix_apply, Finsupp.single_apply] using h2.symm
      rw [Basis.det_apply, ← Matrix.det_transpose (β.toMatrix w), ← Matrix.det_mul, h1,
        Matrix.det_one]
    have hvol : μ (parallelepiped fun i => L (w i)) = k * ENNReal.ofReal |β.det w| := by
      have h1 : (parallelepiped fun i => L (w i)) = L '' parallelepiped w :=
        (image_parallelepiped L.toLinearEquiv.toLinearMap w).symm
      rw [h1, hμ, Measure.smul_apply, hLm.map_apply, L.injective.preimage_image,
        addHaar_parallelepiped_eq_mul volume β w, hβ, mul_one, smul_eq_mul]
    have hfd : HasMFDerivAt 𝓘(ℝ, E) I f (L p) ((A : P →L[ℝ] E).comp (L.symm : E →L[ℝ] P)) := by
      refine HasMFDerivAt.comp (L p) (g := q) ?_ L.symm.hasFDerivAt.hasMFDerivAt
      rw [L.symm_apply_apply]
      exact (hq.mdifferentiable (by simp) p).hasMFDerivAt
    have hd : ∀ i, T.frame i (f (L p)) = mfderiv 𝓘(ℝ, E) I f (L p) (L (w i)) := fun i => by
      rw [hfd.mfderiv]
      exact (congrArg (T.frame i) (hfL p)).trans
        ((A.apply_symm_apply _).symm.trans (congrArg A (L.symm_apply_apply _).symm))
    have hFp := hFo p hpO
    rw [abs_det_mul_chartDensity_eq T.frame ?_ (hf.mdifferentiable (by simp) _) ?_ _ hd, hvol,
      ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.2 hk.ne')) (Or.inl ENNReal.coe_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hk.ne') ENNReal.coe_ne_top,
      one_mul] at hFp
    · have h1 : |c.det| * |β.det w| = 1 := by rw [← abs_mul, hdet, abs_one]
      have h2 : 0 < |β.det w| := abs_pos.2 (right_ne_zero_of_mul_eq_one hdet)
      rw [← ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_eq_ofReal_iff (hF0 p)
        (inv_nonneg.2 h2.le)] at hFp
      exact hFp.trans (eq_inv_of_mul_eq_one_left h1).symm
    · rw [hfL]
      exact mem_chart_source H (q p)
    · rw [hfd.mfderiv]
      exact A.injective.comp L.symm.injective
  · have h2 : f '' (L '' s) = q '' s := by
      rw [← image_comp]
      exact image_congr fun y _ => hfL y
    have hi : InjOn q s := b.injOn.mono (hsO.trans inter_subset_left)
    rw [← h2, frameVolume_image_eq_lintegral T.frame (q p) (hLm.measurableSet_image.2 hs)
      (h2 ▸ hs.image_of_continuousOn_injOn hq.continuous.continuousOn hi) ?_ ?_
      fun y _ => hf.mdifferentiable (by simp) y]
    · change ∫⁻ t in L '' s, _ ∂μ = _
      rw [hμ, Measure.restrict_smul, lintegral_smul_measure, hLm.restrict_map,
        L.injective.preimage_image, hLm.lintegral_map, smul_eq_mul,
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact setLIntegral_congr_fun hs fun y hy => (hFo y (hsO hy)).symm
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
      rw [hfL, hfL] at h
      exact congrArg L (hi hy hz h)
    · rw [h2]
      rintro _ ⟨y, hy, rfl⟩
      rw [← extChartAt_source I]
      exact (hsO hy).2

/-- **Boxes of a given size.** -/
theorem exists_box_of_injOn (hd : finrank ℝ P = finrank ℝ E) {O : Set P} (hO : IsOpen O)
    (hi : InjOn q O) (hp : ∀ p ∈ O, Function.Injective (mfderiv 𝓘(ℝ, P) I q p)) :
    ∃ b : Box T q, b.map.source = O := by
  choose b hb hbO using fun p (h : p ∈ O) => exists_box T hq hd (hp p h) (hO.mem_nhds h)
  obtain ⟨Φ, hΦO, hΦt, hΦ⟩ := exists_partialDiffeomorph_of_injOn
    (fun p h => (⟨(b p h).map, hb p h, fun y hy => ((b p h).eqOn hy).symm⟩ :
      IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ q p)) hi hO
  classical
  let δ (y : P) : ℝ := if h : y ∈ O then (b y h).density y else 0
  have hδ : ∀ p h, EqOn δ (b p h).density (b p h).map.source := fun p h y hy => by
    have hyO := hbO p h hy
    exact (dif_pos hyO).trans ((b y hyO).eqOn_density
      ((b y hyO).map.open_source.inter (b p h).map.open_source) inter_subset_left
      ((b p h).contDiffOn_density.continuousOn.mono inter_subset_right)
      (fun z hz => ((b p h).density_pos z hz.2).le)
      (fun s hs hm => (b p h).volume_image_eq hm (hs.trans inter_subset_right)) ⟨hb y hyO, hy⟩)
  refine ⟨⟨Φ, fun y _ => congrFun hΦ y, δ, ?_, ?_, ?_⟩, hΦO⟩
  · rw [hΦO]
    intro p h
    have hs := (b p h).map.open_source.mem_nhds (hb p h)
    exact (((b p h).contDiffOn_density.contDiffAt hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs (hδ p h))).contDiffWithinAt
  · rw [hΦO]
    exact fun p h => (hδ p h (hb p h)).symm ▸ (b p h).density_pos p (hb p h)
  · rw [hΦ, hΦO, hΦt]
    obtain ⟨t, ht, htO⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun p : O => (b p p.2).map.source) fun p => (b p p.2).map.open_source
    have := ht.to_subtype
    have hO' : ⋃ p : t, (b p.1 p.1.2).map.source = O := by
      rw [iUnion_coe_set, htO]
      exact subset_antisymm (iUnion_subset fun p => hbO p p.2)
        fun p h => mem_iUnion.2 ⟨⟨p, h⟩, hb p h⟩
    have hm (p : O) : q '' (b p p.2).map.source = (b p p.2).map.target := by
      rw [← (b p p.2).eqOn.image_eq]
      exact (b p p.2).map.image_source_eq_target
    have h1 := (Measure.restrict_iUnion_congr (s := fun p : t => q '' (b p.1 p.1.2).map.source)
      (μ := Measure.map q ((volume.restrict O).withDensity fun p => ENNReal.ofReal (δ p)))
      (ν := T.volume)).2 fun p => ?_
    · rw [← image_iUnion, hO'] at h1
      refine (Measure.restrict_eq_self_of_ae_mem ?_).symm.trans h1
      rw [ae_map_iff hq.continuous.aemeasurable (hΦt ▸ Φ.open_target.measurableSet)]
      exact (withDensity_absolutelyContinuous _ _).ae_le
        ((ae_restrict_mem hO.measurableSet).mono fun y hy => mem_image_of_mem q hy)
    · have h2 : q ⁻¹' (b p.1 p.1.2).map.target ∩ O = (b p.1 p.1.2).map.source := by
        rw [← hm]
        refine subset_antisymm (fun y ⟨⟨z, hz, h⟩, hy⟩ => hi (hbO _ _ hz) hy h ▸ hz)
          fun y hy => ⟨mem_image_of_mem q hy, hbO _ _ hy⟩
      have h3 := (b p.1 p.1.2).map.open_source.measurableSet
      have h4 := (b p.1 p.1.2).map.open_target.measurableSet
      rw [hm, ← (b p.1 p.1.2).map_withDensity, Measure.restrict_map hq.continuous.measurable h4,
        restrict_withDensity (hq.continuous.measurable h4),
        Measure.restrict_restrict (hq.continuous.measurable h4), h2,
        withDensity_congr_ae ((ae_restrict_mem h3).mono fun y hy =>
          congrArg ENNReal.ofReal (hδ p.1 p.1.2 hy))]
      exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le
        ((ae_restrict_mem h3).mono fun y hy => ((b p.1 p.1.2).eqOn hy).symm))

end FurtherProofs.InstantonKnot

end
