/-
A smooth map to a manifold of the same dimension has boxes where its differential is injective.
-/
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Box
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Boxes exist

By the inverse function theorem a smooth map from a normed space to a manifold of the same dimension
is a diffeomorphism near each point at which its differential is injective.  In the coordinates that
it gives there, the density of the volume is that in a chart, multiplied by the determinant of the
map read in the chart.

## Main result

* `FurtherProofs.InstantonKnot.exists_box`: a box around each such point.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The determinant of the differential of a smooth map is smooth. -/
theorem contDiffAt_det_fderiv {g : E → E} {y : E} (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => (fderiv ℝ g z).det) y := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  refine (contDiffAt_basis_det (X := fun i z => fderiv ℝ g z (finBasis ℝ E i))
    (fun i => h1.clm_apply contDiffAt_const) (finBasis ℝ E)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  have h := (finBasis ℝ E).det_comp (fderiv ℝ g z : E →ₗ[ℝ] E) (finBasis ℝ E)
  rw [Basis.det_self, mul_one] at h
  exact h.symm

/-- **Boxes exist.**  A smooth map from a normed space to a Riemannian manifold of the same
dimension has a box around each point at which its differential is injective. -/
theorem exists_box [FiniteDimensional ℝ P] [BorelSpace P] [(volume : Measure P).IsAddHaarMeasure]
    [T2Space N] [BoundarylessManifold I N] (T : MetricFrame I N n) {q : P → N}
    (hq : ContMDiff 𝓘(ℝ, P) I ∞ q) (hd : Module.finrank ℝ P = Module.finrank ℝ E) {p : P}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, P) I q p)) {O : Set P} (hO : O ∈ nhds p) :
    ∃ b : Box T q, p ∈ b.map.source ∧ b.map.source ⊆ O := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hb : Function.Bijective (mfderiv 𝓘(ℝ, P) I q p) :=
    ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := P) (V₂ := E) hd
      (f := (mfderiv 𝓘(ℝ, P) I q p).toLinearMap)).1 hp⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, P)) (x := p))
    (Filter.Eventually.of_forall fun y => hq y) hb
  set c := q p
  have hO' : IsOpen (interior O ∩ q ⁻¹' (chartAt H c).source) :=
    isOpen_interior.inter ((chartAt H c).open_source.preimage hq.continuous)
  let Ψ := Φ.toOpenPartialHomeomorph.restrOpen _ hO'
  have hqΨ : EqOn q Ψ Ψ.source := fun y hy => hΦ hy.1
  let b : PartialDiffeomorph 𝓘(ℝ, P) I P N ∞ :=
    { Ψ with
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  -- the model space as a copy of `P`
  let L : P ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hd
  have := L.isAddHaarMeasure_map (volume : Measure P)
  set k := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (Measure.map L volume)
  have hk : 0 < k := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hμ : (finBasis ℝ E).addHaar = (k : ℝ≥0∞) • Measure.map L volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  set f : E → N := q ∘ L.symm
  have hf : ContMDiff 𝓘(ℝ, E) I ∞ f := hq.comp L.symm.contDiff.contMDiff
  have hfL (y : P) : f (L y) = q y := congrArg q (L.symm_apply_apply y)
  set g : E → E := extChartAt I c ∘ f
  have hsrc {y : P} (hy : y ∈ b.source) : q y ∈ (extChartAt I c).source := by
    rw [extChartAt_source]
    exact hy.2.2
  have hg {y : P} (hy : y ∈ b.source) : ContDiffAt ℝ ∞ g (L y) := by
    refine ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt' (n := ∞) ?_).comp _ hf.contMDiffAt)
    rw [hfL]
    exact hy.2.2
  have hdet {y : P} (hy : y ∈ b.source) : (fderiv ℝ g (L y)).det ≠ 0 := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ q (L.symm (L y)) := by
      rw [L.symm_apply_apply]
      exact ⟨Φ, hy.1, hΦ⟩
    have h2 : mfderiv 𝓘(ℝ, E) I f (L y) =
        (mfderiv 𝓘(ℝ, P) I q (L.symm (L y))).comp (L.symm : E →L[ℝ] P) := by
      refine (mfderiv_comp (L y) (h1.mdifferentiableAt (by simp))
        L.symm.differentiableAt.mdifferentiableAt).trans ?_
      rw [mfderiv_eq_fderiv, L.symm.fderiv]
      rfl
    have h3 : Function.Injective (mfderiv 𝓘(ℝ, E) I f (L y)) := by
      rw [h2]
      exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp L.symm.injective
    have h4 : f (L y) ∈ (extChartAt I c).source := by
      rw [hfL]
      exact hsrc hy
    have h6 : fderiv ℝ g (L y) = (tangentCoordChange I (f (L y)) c (f (L y))).comp
        (mfderiv 𝓘(ℝ, E) I f (L y) : E →L[ℝ] E) :=
      HasFDerivAt.fderiv (E := E) (F := E) (𝕜 := ℝ)
        (hasFDerivAt_extChartAt_comp I (hf.mdifferentiable (by simp) _) h4)
    rw [h6]
    have h5 : Function.LeftInverse (tangentCoordChange I c (f (L y)) (f (L y)))
        (tangentCoordChange I (f (L y)) c (f (L y))) := fun w =>
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h4⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    exact fun h => (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      (LinearMap.ker_eq_bot.2 (h5.injective.comp h3))
  set ρ : P → ℝ := fun y => k * (|(fderiv ℝ g (L y)).det| *
    (chartDensity T.frame c (extChartAt I c (q y))).toReal)
  have hρ : ContDiffOn ℝ ∞ ρ b.source := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt (contDiffAt_const.mul (ContDiffAt.mul ?_ ?_))
    · exact ContDiffAt.comp y ((contDiffAt_det_fderiv (hg hy)).abs (hdet hy))
        L.contDiff.contDiffAt
    · have h1 := (T.contDiffOn_toReal_chartDensity c).contDiffAt
        ((isOpen_extChartAt_target_of_boundaryless c).mem_nhds
          ((extChartAt I c).map_source (hsrc hy)))
      have h2 : ContDiffAt ℝ ∞ (fun y => g (L y)) y := (hg hy).comp y L.contDiff.contDiffAt
      have h3 : (fun y => g (L y)) = fun y => extChartAt I c (q y) :=
        funext fun y => congrArg (extChartAt I c) (hfL y)
      rw [h3] at h2
      exact ContDiffAt.comp (g := fun z => (chartDensity T.frame c z).toReal) y h1 h2
  refine ⟨⟨b, fun y hy => (hqΨ hy).symm, ρ, hρ, fun y hy => ?_, ?_⟩,
    ⟨hpΦ, mem_interior_iff_mem_nhds.2 hO, mem_chart_source H c⟩,
    fun y hy => interior_subset hy.2.1⟩
  · exact mul_pos (NNReal.coe_pos.2 hk) (mul_pos (abs_pos.2 (hdet hy))
      (T.toReal_chartDensity_pos c ((extChartAt I c).map_source (hsrc hy))))
  · refine Measure.ext fun t ht => ?_
    have hb0 : MeasurableSet b.source := b.open_source.measurableSet
    have hbt : MeasurableSet b.target := b.open_target.measurableSet
    have h1 : b ⁻¹' t ∩ b.source = q ⁻¹' t ∩ b.source := by
      ext y
      refine and_congr_left fun hy => ?_
      rw [mem_preimage, mem_preimage, hqΨ hy]
      rfl
    have hs : MeasurableSet (q ⁻¹' t ∩ b.source) := (hq.continuous.measurable ht).inter hb0
    have h2 : f '' (L.symm ⁻¹' (q ⁻¹' t ∩ b.source)) = t ∩ b.target := by
      rw [image_comp, image_preimage_eq _ L.symm.surjective, image_preimage_inter, hqΨ.image_eq]
      exact congrArg (t ∩ ·) b.image_source_eq_target
    have h3 : InjOn f (L.symm ⁻¹' (q ⁻¹' t ∩ b.source)) := fun y hy z hz h =>
      L.symm.injective (b.injOn hy.2 hz.2 ((hqΨ hy.2).symm.trans (h.trans (hqΨ hz.2))))
    have hm : AEMeasurable b ((volume.restrict b.source).withDensity fun p =>
        ENNReal.ofReal (ρ p)) :=
      (b.contMDiffOn.continuousOn.aemeasurable hb0).mono_ac (withDensity_absolutelyContinuous _ _)
    rw [Measure.map_apply_of_aemeasurable hm ht, withDensity_apply', Measure.restrict_restrict' hb0,
      h1, Measure.restrict_apply ht, ← h2,
      frameVolume_image_eq_lintegral T.frame c (L.symm.continuous.measurable hs)
        (h2 ▸ ht.inter hbt) h3 ?_ fun y _ => hf.mdifferentiable (by simp) y, hμ,
      Measure.restrict_smul, lintegral_smul_measure]
    · let ψ : P ≃ᵐ E := L.toHomeomorph.toMeasurableEquiv
      have h4 : (Measure.map L volume).restrict (L.symm ⁻¹' (q ⁻¹' t ∩ b.source)) =
          Measure.map ψ (volume.restrict (q ⁻¹' t ∩ b.source)) := by
        refine (ψ.restrict_map volume (L.symm ⁻¹' (q ⁻¹' t ∩ b.source))).trans ?_
        refine congrArg (fun s => Measure.map ψ (volume.restrict s)) ?_
        exact (L.toEquiv.preimage_symm_preimage _)
      rw [h4, lintegral_map_equiv, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_congr_fun hs fun y hy => ?_
      show ENNReal.ofReal (ρ y) = k * (ENNReal.ofReal |(fderiv ℝ g (L y)).det| *
        chartDensity T.frame c (extChartAt I c (f (L y))))
      rw [ENNReal.ofReal_mul k.coe_nonneg, ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_coe_nnreal, hfL, ENNReal.ofReal_toReal
          (T.chartDensity_ne_top c ((extChartAt I c).map_source (hsrc hy.2)))]
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.2.2.2

end FurtherProofs.InstantonKnot
