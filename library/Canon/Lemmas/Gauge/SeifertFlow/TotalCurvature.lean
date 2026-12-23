/-
The total curvature of the fibre data of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.ContactFibre
import Canon.Lemmas.Manifold3.SeifertBlocks.CurvatureIntegral
import Canon.Lemmas.Gauge.TwistedSignature.Space
import Canon.Lemmas.Manifold.Integral.Parametrization

/-!
# The total curvature of Seifert blocks

The coordinates of the chart over one period cover everything but the cores, and in them the volume
of the metric with fibres of length `2π` is the product of the angle and the area of the base.  So
the integral of the curvature of the connection form is a positive multiple of `-∑ α i / β i`.

## Main results

* `Manifold3.SeifertBlocks.exists_pos_totalCurvature`: the total curvature.
-/

open Set Function Filter Topology Bundle Manifold Module MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The coefficient of the volume is the inverse determinant of every positive orthonormal
frame. -/
theorem pointDensity_eq_frame {x : M} (F : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hF : ∀ i j, g.inner x (F i) (F j) = if i = j then 1 else 0)
    (hFo : (F.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    pointDensity g o x = |(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => (F i : EuclideanSpace ℝ (Fin 3))|⁻¹ := by
  have hxx := mem_extChartAt_source (I := 𝓡 3) x
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h := apply_eq_of_orientedOrthonormal (chartBasis g o x x) F (chartBasis_spec hxx).2.1
    (chartBasis_spec hxx).2.2 hF hFo (b.det : TangentSpace (𝓡 3) x [⋀^Fin 3]→ₗ[ℝ] ℝ)
  have hd : b.det (fun i => (chartBasis g o x x i : EuclideanSpace ℝ (Fin 3))) =
      b.det fun i => chartTriple g o x i (extChartAt (𝓡 3) x x) :=
    congrArg _ (funext fun i => ((chartBasis_spec hxx).1 i).trans
      (tangentCoordChange_self (I := 𝓡 3) (v := chartTriple g o x i (extChartAt (𝓡 3) x x)) hxx))
  rw [pointDensity, ← hd]
  exact congrArg (fun r : ℝ => |r|⁻¹) h.symm

end Gauge

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)

include hβ in
/-- The volume in the chart is the angle times the area of the base. -/
theorem abs_det_mul_pointDensity (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ)
    (hL : ∀ i, L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) = realComplexBasis i)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : (L y).2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    |(mfderiv (𝓡 3) (𝓡 3) (B.chart ∘ L) y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det| *
      Gauge.pointDensity (B.contactMetric hβ one_ne_zero) o (B.chart (L y)) =
        baseDensity β (L y).2 ^ 2 := by
  obtain ⟨F, hF, hFo, hF0, c, hc, hF1, hF2⟩ := B.exists_frame_chart hβ hy
  rw [Gauge.pointDensity_eq_frame F hF hFo]
  set bE := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hbE
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ × ℂ, v = ![((1, 0) : ℝ × ℂ),
      (-(c * connectionForm α β (L y).2 1), (c : ℂ)),
      (-(c * connectionForm α β (L y).2 Complex.I), (c : ℂ) * Complex.I)] := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      G = mfderiv (𝓡 3) (𝓡 3) (B.chart ∘ L) y := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : ∀ u : ℝ × ℂ, G (L.symm u) =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (L y) u : EuclideanSpace ℝ (Fin 3)) := fun u => by
    have hLd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) L y (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ) :=
      L.hasFDerivAt.hasMFDerivAt
    rw [hGdef, mfderiv_comp y ((B.contMDiffAt_chart hβ hy).mdifferentiableAt (by simp))
      hLd.mdifferentiableAt, hLd.mfderiv]
    exact congrArg _ (L.apply_symm_apply u)
  have hFv : (fun i => (F i : EuclideanSpace ℝ (Fin 3))) =
      G.toLinearMap ∘ fun i => L.symm (v i) := by
    funext i
    refine Eq.trans ?_ (hG (v i)).symm
    fin_cases i <;> simp only [hv] <;> [exact hF0; exact hF1; exact hF2]
  have hdet : bE.det (fun i => L.symm (v i)) = c ^ 2 := by
    have hmap : realComplexBasis.map L.symm.toLinearEquiv = bE :=
      Basis.eq_of_apply_eq fun i => by
        rw [Basis.map_apply, ← hL i]
        exact L.symm_apply_apply _
    rw [← hmap, Basis.det_map]
    rw [show (⇑L.symm.toLinearEquiv.symm ∘ fun i => L.symm (v i)) = v from
      funext fun i => L.apply_symm_apply (v i)]
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, hv, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two]
    ring
  obtain ⟨h0, h1⟩ : (L y).2 ≠ 0 ∧ (L y).2 ≠ 1 := by simpa using hy
  have hd := baseDensity_pos hβ h0 h1
  have hne : LinearMap.det G.toLinearMap ≠ 0 := fun h => by
    refine (bE.isUnit_det (F : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))).ne_zero ?_
    exact (congrArg bE.det hFv).trans (by rw [Basis.det_comp, h, zero_mul])
  have hne' := abs_ne_zero.2 hne
  rw [show bE.det (fun i => (F i : EuclideanSpace ℝ (Fin 3))) =
      LinearMap.det G.toLinearMap * c ^ 2 from (congrArg bE.det hFv).trans (by
        rw [Basis.det_comp, hdet]), abs_mul, abs_of_nonneg (sq_nonneg c), hc]
  change |LinearMap.det G.toLinearMap| * _ = _
  field_simp

variable [T2Space M] [CompactSpace M] [MeasurableSpace (EuclideanSpace ℝ (Fin 3))]
  [BorelSpace (EuclideanSpace ℝ (Fin 3))] (μ : Measure (EuclideanSpace ℝ (Fin 3)))
  [μ.IsAddHaarMeasure]

include hβ in
/-- **The total curvature** is a positive multiple of `-∑ α i / β i`. -/
theorem exists_pos_totalCurvature : ∃ k : ℝ, 0 < k ∧
    ∑ d ∈ DiracSystem.SectionCharts.chartIndex (𝓡 3) M, Manifold.chartIntegral (𝓡 3) μ
      (fun x => Gauge.pointDensity (B.contactMetric hβ one_ne_zero) o x * B.contactCurvature x) d
      ((Manifold.chartPartition (𝓡 3) M).1 d) = k * ∑ i, -((α i : ℝ) / β i) := by
  set bE := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ,
      ∀ i, L (bE i) = realComplexBasis i :=
    ⟨(bE.equiv realComplexBasis (Equiv.refl _)).toContinuousLinearEquiv, fun i => by simp⟩
  set D : M → ℝ := fun x =>
    Gauge.pointDensity (B.contactMetric hβ one_ne_zero) o x * B.contactCurvature x
  set S : Set (ℝ × ℂ) := Ico 0 (2 * Real.pi) ×ˢ ({0, 1}ᶜ : Set ℂ)
  have hS : MeasurableSet S := measurableSet_Ico.prod (toFinite _).measurableSet.compl
  have hU : MeasurableSet (L ⁻¹' S) := L.continuous.measurable hS
  have hDc : Manifold.IsContinuousDensity (𝓡 3) D := fun d => by
    have h1 : ContinuousOn (fun x => |bE.det fun i => Gauge.chartTriple
        (B.contactMetric hβ one_ne_zero) o d i (extChartAt (𝓡 3) d x)|⁻¹)
        (extChartAt (𝓡 3) d).source := by
      refine ContinuousOn.inv₀ (ContinuousOn.abs ?_) fun x hx =>
        abs_ne_zero.2 (Gauge.det_chartTriple_ne_zero hx)
      simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
      have hc : ∀ i j, ContinuousOn (fun x => bE.repr (Gauge.chartTriple
          (B.contactMetric hβ one_ne_zero) o d i (extChartAt (𝓡 3) d x)) j)
          (extChartAt (𝓡 3) d).source := fun i j =>
        ((bE.coord j).continuous_of_finiteDimensional.comp_continuousOn
          (Gauge.contDiffOn_chartTriple _ _ d i).continuousOn).comp
          (continuousOn_extChartAt d) (extChartAt (𝓡 3) d).mapsTo
      exact (((((hc 0 0).mul (hc 1 1)).mul (hc 2 2)).sub (((hc 0 0).mul (hc 2 1)).mul (hc 1 2))).sub
        (((hc 1 0).mul (hc 0 1)).mul (hc 2 2))).add (((hc 1 0).mul (hc 2 1)).mul (hc 0 2))
        |>.add (((hc 2 0).mul (hc 0 1)).mul (hc 1 2))
        |>.sub (((hc 2 0).mul (hc 1 1)).mul (hc 0 2))
    refine (h1.mul (B.contMDiff_contactCurvature hβ).continuous.continuousOn).congr fun x hx => ?_
    simp only [D, smul_eq_mul, ← mul_assoc]
    rw [Gauge.chartJac_mul_pointDensity hx]
    rfl
  have hcs : HasCompactSupport D := HasCompactSupport.of_compactSpace D
  have hmd : ∀ y ∈ L ⁻¹' S, MDifferentiableAt (𝓡 3) (𝓡 3) (B.chart ∘ L) y := fun y hy =>
    ((B.contMDiffAt_chart hβ hy.2).mdifferentiableAt (by simp)).comp y
      L.differentiableAt.mdifferentiableAt
  have hinj : InjOn (B.chart ∘ L) (L ⁻¹' S) := fun y hy y' hy' h => L.injective <| by
    obtain ⟨hz, n, hn⟩ := (B.chart_eq_iff hβ (L y).1 (L y').1 hy.2 hy'.2).1 h
    refine Prod.ext ?_ hz
    have hlt : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hn, abs_lt]
      constructor <;> linarith [hy.1.1, hy.1.2, hy'.1.1, hy'.1.2]
    have hn0 : n = 0 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simpa [hn0, sub_eq_zero] using hn
  have hnull : ∀ x : M, μ ((extChartAt (𝓡 3) x).target \
      (extChartAt (𝓡 3) x).symm ⁻¹' ((B.chart ∘ L) '' (L ⁻¹' S))) = 0 := fun x => by
    set T : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun i => extChartAt (𝓡 3) x ∘ B.torus i ∘ L
    set P : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
      fun i => {y | (L y).2 = 0} ∩ (B.torus i ∘ L) ⁻¹' (extChartAt (𝓡 3) x).source
    refine measure_mono_null (t := ⋃ i, T i '' P i) (fun z hz => ?_)
      (measure_iUnion_null fun i => addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
        ?_ (measure_mono_null inter_subset_left ?_))
    · rcases B.exists_eq_chart_or_core hβ ((extChartAt (𝓡 3) x).symm z) with
        ⟨φ, w, hw, hx⟩ | ⟨i, t, hx⟩
      · refine absurd ⟨L.symm (toIcoMod Real.two_pi_pos 0 φ, w), ?_, ?_⟩ hz.2
        · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 φ
          rw [zero_add] at h
          simp [S, h.1, h.2, hw]
        · rw [← hx]
          simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
          exact (B.chart_eq_iff hβ _ φ hw hw).2 ⟨rfl, -toIcoDiv Real.two_pi_pos 0 φ, by
            rw [toIcoMod]; simp⟩
      · refine mem_iUnion.2 ⟨i, L.symm (t, 0), ⟨by simp, ?_⟩, ?_⟩
        · simpa [hx] using (extChartAt (𝓡 3) x).map_target hz.1
        · simp only [T, comp_apply, ContinuousLinearEquiv.apply_symm_apply, hx]
          exact (extChartAt (𝓡 3) x).right_inv hz.1
    · intro y hy
      exact ((mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_extChartAt (by simpa [extChartAt_source] using hy.2)).comp y
          (((B.contMDiff_torus i).mdifferentiable (by simp) _).comp y
            L.differentiableAt.mdifferentiableAt)))).differentiableWithinAt
    · let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
        LinearMap.ker ((LinearMap.snd ℝ ℝ ℂ).comp (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ))
      refine measure_mono_null (t := (K : Set _)) (fun y hy => by simpa [K] using hy)
        (Measure.addHaar_submodule μ K fun h => ?_)
      have h' : L.symm (0, 1) ∈ K := h ▸ trivial
      simp [K] at h'
  set ν : Measure (ℝ × ℂ) := (volume : Measure ℝ).prod (volume : Measure ℂ)
  have hmap : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  obtain ⟨k, hk, hkν⟩ : ∃ k : ℝ, 0 < k ∧ μ.map L = ENNReal.ofReal k • ν := by
    have h := Measure.isAddLeftInvariant_eq_smul (μ.map L) ν
    refine ⟨(Measure.addHaarScalarFactor (μ.map L) ν : ℝ),
      NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _), ?_⟩
    rw [ENNReal.ofReal_coe_nnreal]
    exact h
  refine ⟨k * (4 * Real.pi ^ 2), by positivity, ?_⟩
  have hsum : ∑ d ∈ DiracSystem.SectionCharts.chartIndex (𝓡 3) M, Manifold.chartIntegral (𝓡 3) μ D
      d ((Manifold.chartPartition (𝓡 3) M).1 d) = ∑ᶠ d, Manifold.chartIntegral (𝓡 3) μ D (id d)
        ((Manifold.chartPartition (𝓡 3) M).1 d) := by
    refine (finsum_eq_sum_of_support_subset _ fun d hd => ?_).symm
    by_contra h
    exact hd (Manifold.chartIntegral_eq_zero (𝓡 3) μ D d _ fun y =>
      .inl (DiracSystem.SectionCharts.chartPartition_eq_zero h y))
  rw [hsum]
  refine (Manifold.finsum_chartIntegral_eq_setIntegral (𝓡 3) μ hcs hDc
    (Manifold.chartPartition (𝓡 3) M).1.toPartitionOfUnity id
    (fun d => DiracSystem.SectionCharts.tsupport_chartPartition d) hU hmd hinj hnull).trans ?_
  have hcongr : EqOn (fun y => |(mfderiv (𝓡 3) (𝓡 3) (B.chart ∘ L) y :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det| • D ((B.chart ∘ L) y))
      (fun y => (fun q : ℝ × ℂ => baseCurvature α β q.2 * baseDensity β q.2 ^ 2) (L y))
      (L ⁻¹' S) := fun y hy => by
    simp only [D, comp_apply, smul_eq_mul, ← mul_assoc]
    rw [B.abs_det_mul_pointDensity hβ L hL hy.2, B.contactCurvature_chart hβ hy.2]
    ring
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [setIntegral_congr_fun hU hcongr]
  refine (hemb.setIntegral_map (μ := μ)
    (fun q : ℝ × ℂ => baseCurvature α β q.2 * baseDensity β q.2 ^ 2) S).symm.trans ?_
  rw [hkν, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hk.le]
  have hprod : ∫ q in S, baseCurvature α β q.2 * baseDensity β q.2 ^ 2 ∂ν =
      2 * Real.pi * (2 * Real.pi * ∑ i, -((α i : ℝ) / β i)) := by
    rw [← integral_baseCurvature hβ]
    have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))
      (fun _ => (1 : ℝ)) (fun z => baseCurvature α β z * baseDensity β z ^ 2)
      (Ico 0 (2 * Real.pi)) ({0, 1}ᶜ : Set ℂ)
    simpa [ν, S, Real.two_pi_pos.le] using h
  rw [hprod, smul_eq_mul]
  ring

end Manifold3.SeifertBlocks

end
