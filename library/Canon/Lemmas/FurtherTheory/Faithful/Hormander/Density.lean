import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Laplacian
import Canon.Lemmas.Manifold.EllipticPatch.Volume

/-!
# Smooth measures on the base of a positive line bundle

The Riemannian measure of a metric is a smooth measure in the charts of a positive line bundle, and
any two smooth measures differ by a smooth positive factor. So integral identities for one of them
can be used for the other.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.chartDeriv`: the derivative of the inverse of a chart at its
  centre.
* `FurtherTheory.Faithful.PositiveLine.densityRatio`: the quotient of two densities.

## Main results

* `FurtherTheory.Faithful.PositiveLine.exists_density_eq_volumeMeasure`: Riemannian measures.
* `FurtherTheory.Faithful.PositiveLine.contMDiff_densityRatio`: the quotient is smooth.
* `FurtherTheory.Faithful.PositiveLine.integral_eq_integral_densityRatio_mul`: change of measure.
-/

open MeasureTheory Filter Matrix Manifold
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- A density and its transport. -/
theorem withDensity_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α ≃ᵐ β)
    (μ : Measure α) (g : β → ENNReal) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, f.map_apply, withDensity_apply _ (f.measurable hs), f.restrict_map,
    f.measurableEmbedding.lintegral_map]
  rfl

namespace PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (L : PositiveLine n m M P)

/-- The derivative at a point of the inverse of the chart there. -/
def chartDeriv (p : M) : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv 𝓘(ℝ, Fin m → ℂ) (𝓡 n) (L.chart p).symm (L.chart p p)

theorem mdifferentiableAt_symm (p : M) :
    MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) (𝓡 n) (L.chart p).symm (L.chart p p) :=
  ((L.contMDiffOn_symm p).contMDiffAt ((L.chart p).open_target.mem_nhds
    ((L.chart p).map_source (L.mem_source p)))).mdifferentiableAt (by simp)

/-- The derivative is invertible. -/
theorem bijective_chartDeriv (p : M) : Function.Bijective (L.chartDeriv p) := by
  have hp := (L.chart p).open_source.mem_nhds (L.mem_source p)
  have h1 : ∀ q, q = p → MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin m → ℂ) (L.chart p) q := by
    rintro _ rfl
    exact ((L.contMDiffOn_chart _).contMDiffAt hp).mdifferentiableAt (by simp)
  constructor
  · have h2 : L.chart p ∘ (L.chart p).symm =ᶠ[𝓝 (L.chart p p)] id := by
      filter_upwards [(L.chart p).open_target.mem_nhds ((L.chart p).map_source (L.mem_source p))]
        with q hq using (L.chart p).right_inv hq
    have h3 := mfderiv_comp (L.chart p p) (h1 _ ((L.chart p).left_inv (L.mem_source p)))
      (L.mdifferentiableAt_symm p)
    rw [h2.mfderiv_eq, mfderiv_id] at h3
    intro v w hvw
    have h4 := fun u => congrArg (fun T : (Fin m → ℂ) →L[ℝ] Fin m → ℂ => T u) h3
    exact (h4 v).trans ((congrArg _ hvw).trans (h4 w).symm)
  · have h2 : (L.chart p).symm ∘ L.chart p =ᶠ[𝓝 p] id := by
      filter_upwards [hp] with q hq using (L.chart p).left_inv hq
    have h3 := mfderiv_comp p (L.mdifferentiableAt_symm p) (h1 p rfl)
    rw [h2.mfderiv_eq, mfderiv_id] at h3
    exact fun v => ⟨mfderiv (𝓡 n) 𝓘(ℝ, Fin m → ℂ) (L.chart p) p v,
      (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T v) h3).symm⟩

/-- The derivative as an equivalence. -/
def chartDerivEquiv (p : M) : (Fin m → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofBijective (L.chartDeriv p).toLinearMap
    (L.bijective_chartDeriv p)).toContinuousLinearEquiv

/-- The chart at a point with values in a Euclidean space. -/
def realChart (p : M) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
  (L.chart p).transHomeomorph (L.chartDerivEquiv p).toHomeomorph

theorem contMDiffOn_realChart (p : M) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (L.realChart p) (L.realChart p).source :=
  (L.chartDerivEquiv p).contDiff.contMDiff.comp_contMDiffOn (L.contMDiffOn_chart p)

theorem contMDiffOn_realChart_symm (p : M) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (L.realChart p).symm (L.realChart p).target :=
  (L.contMDiffOn_symm p).comp (L.chartDerivEquiv p).symm.contDiff.contMDiff.contMDiffOn fun _ h => h

variable [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 n) ∞ M]

/-- The Riemannian measure of a metric is a smooth measure. -/
theorem exists_density_eq_volumeMeasure
    (G : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    ∃ ν : L.Density, ν.measure = Riemannian.volumeMeasure G := by
  have hc : ∀ x : M, ∃ c : NNReal, 0 < c ∧ (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      c • (volume : Measure (Fin m → ℂ)).map (L.chartDerivEquiv x) := fun x =>
    ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  choose c hc0 hc using hc
  have hm := fun x => Riemannian.isMetricOn_chartMetric_of_smooth G (L.contMDiffOn_realChart x)
    (L.contMDiffOn_realChart_symm x)
  set δ : M → EuclideanSpace ℝ (Fin n) → ℝ := fun x => Riemannian.Coord.volDensity
    (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric G.inner (L.realChart x))
  have hA : ∀ x, ∀ z ∈ (L.chart x).target, L.chartDerivEquiv x z ∈ (L.realChart x).target :=
    fun x z hz => by
      show (L.chartDerivEquiv x).symm (L.chartDerivEquiv x z) ∈ (L.chart x).target
      rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hδ : ∀ x, ∀ z ∈ (L.chart x).target, 0 < c x * δ x (L.chartDerivEquiv x z) := fun x z hz =>
    mul_pos (hc0 x) (Riemannian.Coord.volDensity_pos (hm x) (hA x z hz))
  refine ⟨⟨Riemannian.volumeMeasure G, fun x z => Real.log (c x * δ x (L.chartDerivEquiv x z)),
    fun x => ?_, fun x => ?_⟩, rfl⟩
  · exact (contDiffOn_const.mul ((Riemannian.Coord.contDiffOn_volDensity (hm x)).comp
      (L.chartDerivEquiv x).contDiff.contDiffOn (hA x))).log fun z hz => (hδ x z hz).ne'
  · have hT := (L.chart x).open_target.measurableSet
    set A := (L.chartDerivEquiv x).toHomeomorph.toMeasurableEquiv with hAdef
    have hpre : A ⁻¹' (L.realChart x).target = (L.chart x).target := by
      ext z
      show (L.chartDerivEquiv x).symm (L.chartDerivEquiv x z) ∈ (L.chart x).target ↔ _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have h1 : (volume.withDensity (Riemannian.chartVolumeDensity G (L.realChart x))).restrict
        (L.realChart x).target = ((volume.restrict (L.chart x).target).withDensity fun z =>
          ENNReal.ofReal (Real.exp (Real.log (c x * δ x (L.chartDerivEquiv x z))))).map A := by
      rw [restrict_withDensity (L.realChart x).open_target.measurableSet, hc x]
      show (((c x : ENNReal) • Measure.map A volume).restrict _).withDensity _ = _
      rw [Measure.restrict_smul, A.restrict_map, hpre, withDensity_smul_measure,
        withDensity_map_equiv, ← Measure.map_smul, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
      refine congrArg (Measure.map A) (withDensity_congr_ae ?_)
      filter_upwards [ae_restrict_mem hT] with z hz
      rw [Real.exp_log (hδ x z hz), ENNReal.ofReal_mul (NNReal.coe_nonneg (c x)),
        ENNReal.ofReal_coe_nnreal]
      rfl
    refine (Riemannian.volumeMeasure_restrict_source_eq G (L.contMDiffOn_realChart_symm x)).trans ?_
    rw [Riemannian.chartVolumeMeasure, h1, AEMeasurable.map_map_of_aemeasurable]
    · refine Measure.map_congr (ae_of_all _ fun z => ?_)
      show (L.chart x).symm ((L.chartDerivEquiv x).symm (L.chartDerivEquiv x z)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · rw [← h1]
      exact (L.realChart x).continuousOn_symm.aemeasurable
        (L.realChart x).open_target.measurableSet
    · exact A.measurable.aemeasurable

variable {L} (ν ν' : L.Density)

/-- The quotient of the densities of two smooth measures. -/
def densityRatio (p : M) : ℝ :=
  Real.exp (ν.log p (L.chart p p) - ν'.log p (L.chart p p))

omit [IsManifold (𝓡 n) ∞ M] in
/-- An integral for one measure as an integral for the other, in a chart. -/
theorem integral_eq_integral_exp_mul (x : M) {h : M → ℂ} (hh : Continuous h)
    (h0 : ∀ p ∉ (L.chart x).source, h p = 0) :
    ∫ p, h p ∂ν.measure =
      ∫ p, (Real.exp (ν.log x (L.chart x p) - ν'.log x (L.chart x p)) : ℂ) * h p ∂ν'.measure := by
  have hc : ContinuousOn (fun p =>
      (Real.exp (ν.log x (L.chart x p) - ν'.log x (L.chart x p)) : ℂ) * h p) (L.chart x).source :=
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      (((ν.contDiffOn_log x).continuousOn.comp (L.chart x).continuousOn (L.chart x).mapsTo).sub
        ((ν'.contDiffOn_log x).continuousOn.comp (L.chart x).continuousOn
          (L.chart x).mapsTo)))).mul hh.continuousOn
  rw [ν.integral_eq x hh.aestronglyMeasurable h0, ν'.integral_eq x
    (hc.aestronglyMeasurable (L.chart x).open_source.measurableSet)
    fun p hp => by rw [h0 p hp, mul_zero]]
  refine setIntegral_congr_fun (L.chart x).open_target.measurableSet fun z hz => ?_
  simp only [(L.chart x).right_inv hz, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

/-- The quotient of the densities can be read in any chart. -/
theorem densityRatio_eq [T2Space M] {x p : M} (hp : p ∈ (L.chart x).source) :
    densityRatio ν ν' p = Real.exp (ν.log x (L.chart x p) - ν'.log x (L.chart x p)) := by
  set F : M → M → ℝ := fun x q => Real.exp (ν.log x (L.chart x q) - ν'.log x (L.chart x q))
  have hF : ∀ x, ∀ q ∈ (L.chart x).source, ContinuousAt (F x) q := fun x q hq => by
    have hn := (L.chart x).open_target.mem_nhds ((L.chart x).map_source hq)
    exact Real.continuous_exp.continuousAt.comp
      ((((ν.contDiffOn_log x).contDiffAt hn).continuousAt.sub
        ((ν'.contDiffOn_log x).contDiffAt hn).continuousAt).comp ((L.chart x).continuousAt hq))
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.1
    (Filter.inter_mem ((L.chart x).open_source.mem_nhds hp)
      ((L.chart p).open_source.mem_nhds (L.mem_source p)))
  have hcont : ∀ G : M → ℝ, (∀ q ∈ tsupport b, ContinuousAt G q) → Continuous fun q => b q * G q :=
    fun G hG => continuous_of_tsupport fun q hq =>
      b.continuous.continuousAt.mul (hG q (tsupport_mul_subset_left hq))
  have hint : ∀ G : M → ℝ, (∀ q ∈ tsupport b, ContinuousAt G q) →
      Integrable (fun q => b q * G q) ν'.measure := fun G hG =>
    (hcont G hG).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
  set D : M → ℝ := fun q => F p q - F x q
  have hD : ∀ q ∈ tsupport b, ContinuousAt D q := fun q hq =>
    (hF p q (hb hq).2).sub (hF x q (hb hq).1)
  have h0 : ∀ y, (∀ q ∈ tsupport b, q ∈ (L.chart y).source) →
      ∫ q, ((b q * D q : ℝ) : ℂ) ∂ν.measure = ∫ q, ((b q * (F y q * D q) : ℝ) : ℂ) ∂ν'.measure :=
    fun y hy => by
      have h := integral_eq_integral_exp_mul ν ν' y (h := fun q => ((b q * D q : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp (hcont D hD)) fun q hq => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hq (hy q h), zero_mul, Complex.ofReal_zero]
      refine h.trans (integral_congr_ae (ae_of_all _ fun q => ?_))
      simp only [F]
      push_cast
      ring
  have h1 : ∫ q, b q * (D q * D q) ∂ν'.measure = 0 := by
    have h2 := (h0 p fun q hq => (hb hq).2).symm.trans (h0 x fun q hq => (hb hq).1)
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h2
    rw [← sub_eq_zero, ← integral_sub
      (hint (fun q => F p q * D q) fun q hq => (hF p q (hb hq).2).mul (hD q hq))
      (hint (fun q => F x q * D q) fun q hq => (hF x q (hb hq).1).mul (hD q hq))] at h2
    rw [← h2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [D]
    ring
  have hDD : ∀ q ∈ tsupport b, ContinuousAt (fun q => D q * D q) q := fun q hq =>
    (hD q hq).mul (hD q hq)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun q => mul_nonneg b.nonneg (mul_self_nonneg (D q)))
    (hint _ hDD)).1 h1
  have h4 : b p * (D p * D p) = 0 :=
    congrFun (((hcont _ hDD).ae_eq_iff_eq ν'.measure continuous_const).1 h3) p
  rw [b.eq_one, one_mul, mul_self_eq_zero] at h4
  exact sub_eq_zero.1 h4

/-- The quotient of the densities is smooth. -/
theorem contMDiff_densityRatio [T2Space M] :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (densityRatio ν ν') := fun x => by
  have hx := (L.chart x).open_source.mem_nhds (L.mem_source x)
  have hn := (L.chart x).open_target.mem_nhds ((L.chart x).map_source (L.mem_source x))
  have h : ContDiffAt ℝ ∞ (fun z => Real.exp (ν.log x z - ν'.log x z)) (L.chart x x) :=
    (((ν.contDiffOn_log x).contDiffAt hn).sub ((ν'.contDiffOn_log x).contDiffAt hn)).exp
  refine (h.contMDiffAt.comp x ((L.contMDiffOn_chart x).contMDiffAt hx)).congr_of_eventuallyEq ?_
  filter_upwards [hx] with p hp using densityRatio_eq ν ν' hp

/-- An integral for one smooth measure as an integral for another. -/
theorem integral_eq_integral_densityRatio_mul [T2Space M] [CompactSpace M] {h : M → ℂ}
    (hh : Continuous h) :
    ∫ p, h p ∂ν.measure = ∫ p, (densityRatio ν ν' p : ℂ) * h p ∂ν'.measure := by
  obtain ⟨t, f, hf⟩ := exists_partitionOfUnity (L := L)
  have hint : ∀ {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {φ : M → ℂ}, Continuous φ →
      Integrable φ μ := fun hφ =>
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfh : ∀ i, Continuous fun p => (f i p : ℂ) * h p := fun i =>
    (Complex.continuous_ofReal.comp (f i).contMDiff.continuous).mul hh
  have hr : Continuous fun p => (densityRatio ν ν' p : ℂ) :=
    Complex.continuous_ofReal.comp (contMDiff_densityRatio ν ν').continuous
  have hsum : ∀ p, h p = ∑ i, (f i p : ℂ) * h p := fun p => by
    have h1 : ∑ i, f i p = 1 :=
      (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (Set.mem_univ _))
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
  calc ∫ p, h p ∂ν.measure = ∫ p, ∑ i, (f i p : ℂ) * h p ∂ν.measure :=
        integral_congr_ae (ae_of_all _ hsum)
    _ = ∫ p, ∑ i, (densityRatio ν ν' p : ℂ) * ((f i p : ℂ) * h p) ∂ν'.measure := by
        rw [integral_finsetSum _ fun i _ => hint (hfh i),
          integral_finsetSum _ fun i _ => hint (φ := fun p =>
            (densityRatio ν ν' p : ℂ) * ((f i p : ℂ) * h p)) (hr.mul (hfh i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h0 : ∀ p ∉ (L.chart i.1).source, (f i p : ℂ) * h p = 0 := fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hp (hf i h), Complex.ofReal_zero, zero_mul]
        rw [integral_eq_integral_exp_mul ν ν' i.1 (hfh i) h0]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ (L.chart i.1).source
        · simp only [densityRatio_eq ν ν' hp]
        · simp only [h0 p hp, mul_zero]
    _ = _ := integral_congr_ae (ae_of_all _ fun p => by
        simp only [← Finset.mul_sum, ← hsum])

end PositiveLine

end FurtherTheory.Faithful
