/-
Integrals of forms of top degree as integrals for the Riemannian volume.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Manifold.Integral

/-!
# Integrals of forms of top degree

On an oriented Riemannian manifold without boundary the integral of a form of top degree with
compact support is the integral of its value on the positive orthonormal frames for the Riemannian
volume.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.integral_eq_of_hasCompactSupport`
* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.integral_eq`: compact manifolds.
-/

open scoped Manifold ContDiff
open Set Module MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {o : Manifold.Orientation I M} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- In a chart a form of top degree is its value on the frame times the density of the volume. -/
theorem IsOriented.frameSign_smul_apply (hT : T.IsOriented o) (h : n = finrank ℝ E) {c x : M}
    (hx : x ∈ (extChartAt I c).source) (α : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] W) :
    frameSign (o.toFun x) (chartFrame I c x) • α x (fun i => chartFrame I c x (Fin.cast h i)) =
      (chartDensity T.frame c (extChartAt I c x)).toReal • α x fun i => T.frame i x := by
  subst h
  obtain ⟨_, ho⟩ := hT
  have ho : frameSign (o.toFun x) (fun i => T.frame i x) = 1 := ho x
  obtain ⟨B, hB, -⟩ := exists_basis_of_frameSign_eq_one ho
  set b := finBasis ℝ E
  set R : E →ₗ[ℝ] E := b.constr ℝ fun i => (T.frame i x : E)
  set L := tangentCoordChange I c x x
  set A := tangentCoordChange I x c x
  have hR (i) : R (b i) = T.frame i x := b.constr_basis ℝ _ i
  have h1 := frameSign_smul_apply_comp I o α rfl b x R
  have h2 := frameSign_smul_apply_comp I o α rfl b x (L : E →ₗ[ℝ] E)
  simp only [hR] at h1
  rw [ho, one_smul] at h1
  have hR0 : LinearMap.det R ≠ 0 := by
    have h := b.det_comp R b
    rw [b.det_self, mul_one] at h
    rw [← h]
    refine (congrArg (fun v => IsUnit (b.det v)) (funext fun i => ?_)).mp
      (b.isUnit_det (show Basis (Fin (finrank ℝ E)) ℝ E from B)) |>.ne_zero
    exact (congrFun hB i).trans (hR i).symm
  have hA : A.det * L.det = 1 := by
    have h : A.comp L = ContinuousLinearMap.id ℝ E := by
      ext v
      exact (tangentCoordChange_comp (I := I) ⟨⟨hx, mem_extChartAt_source (I := I) x⟩, hx⟩).trans
        (tangentCoordChange_self (I := I) hx)
    have h3 := congrArg ContinuousLinearMap.det h
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h3
    exact h3.trans (by simp [ContinuousLinearMap.det])
  have h3 : (chartDensity T.frame c (extChartAt I c x)).toReal =
      (|A.det| * |LinearMap.det R|)⁻¹ := by
    have h4 : (fun i => A (T.frame i x)) = ((A : E →ₗ[ℝ] E) ∘ₗ R) ∘ b :=
      funext fun i => congrArg A (hR i).symm
    rw [chartDensity_extChartAt _ hx, h4, Measure.addHaar_parallelepiped, b.det_comp, b.det_self,
      mul_one, LinearMap.det_comp, ENNReal.toReal_inv, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_mul]
  refine h2.trans ?_
  have h5 : |LinearMap.det (L : E →ₗ[ℝ] E)| = |A.det|⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← abs_mul]; exact (congrArg _ hA).trans abs_one)
  refine Eq.trans ?_ (congrArg _ h1).symm
  rw [h3, h5, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hR0), mul_one]

variable [BoundarylessManifold I M]

/-- The value of a form of top degree on the frames is continuous. -/
theorem IsOriented.continuous_apply_frame (hT : T.IsOriented o)
    {α : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] W} (hα : ContinuousInCharts I α) :
    Continuous fun x => α x fun i => T.frame i x := by
  have hn : n = finrank ℝ E := hT.choose.symm
  refine continuous_iff_continuousAt.2 fun c => ContinuousOn.continuousAt ?_
    (extChartAt_source_mem_nhds (I := I) c)
  have h1 : ContinuousOn (fun x => frameSign (o.toFun x) (chartFrame I c x))
      (extChartAt I c).source := fun x hx => (continuousAt_const.congr
    (Filter.EventuallyEq.symm (frameSign_chartFrame_eventuallyEq I o hx))).continuousWithinAt
  have h2 : ContinuousOn (fun x => (chartDensity T.frame c (extChartAt I c x)).toReal)
      (extChartAt I c).source := (T.contDiffOn_toReal_chartDensity c).continuousOn.comp
    (continuousOn_extChartAt c) fun x hx => (extChartAt I c).map_source hx
  have h3 (x : M) (hx : x ∈ (extChartAt I c).source) :
      (chartDensity T.frame c (extChartAt I c x)).toReal ≠ 0 :=
    (T.toReal_chartDensity_pos c ((extChartAt I c).map_source hx)).ne'
  refine ((h2.inv₀ h3).smul (h1.smul (hα c fun i => finBasis ℝ E (Fin.cast hn i)))).congr
    fun x hx => ?_
  exact (inv_smul_eq_iff₀ (h3 x hx)).2 (hT.frameSign_smul_apply hn hx α) |>.symm

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **The integral of a form of top degree** with compact support is that of its value on the frames
for the volume. -/
theorem IsOriented.integral_eq_of_hasCompactSupport [SigmaCompactSpace M] (hT : T.IsOriented o)
    {α : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] W}
    (hα : Continuous fun x => α x fun i => T.frame i x)
    (hs : HasCompactSupport fun x => α x fun i => T.frame i x) :
    Manifold.integral I o α = ∫ x, α x (fun i => T.frame i x) ∂T.volume := by
  have hn : n = finrank ℝ E := hT.choose.symm
  set φ : M → W := fun x => α x fun i => T.frame i x
  set ρ := (chartPartition I M).1
  have hi (c : M) : Integrable (fun x => ρ c x • φ x) T.volume :=
    ((ρ c).contMDiff.continuous.smul hα).integrable_of_hasCompactSupport hs.smul_left
  have h1 (c : M) : ∫ y in (extChartAt I c).target, (ρ c ((extChartAt I c).symm y) *
      frameSign (o.toFun ((extChartAt I c).symm y)) (chartFrame I c ((extChartAt I c).symm y))) •
        α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast hn i))
        ∂(finBasis ℝ E).addHaar = ∫ x, ρ c x • φ x ∂T.volume := by
    have h0 (x : M) (hx : x ∉ (chartAt H c).source) : ρ c x • φ x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx ((chartPartition I M).2 c h), zero_smul]
    have hm : AEStronglyMeasurable (fun x => ρ c x • φ x) (chartVolume T.frame c) := by
      rw [← frameVolume_restrict_chartAt_source T.frame c]
      exact (hi c).aestronglyMeasurable.restrict
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      frameVolume_restrict_chartAt_source, T.integral_chartVolume c hm]
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun y hy => ?_
    have h2 := hT.frameSign_smul_apply hn ((extChartAt I c).map_target hy) α
    rw [(extChartAt I c).right_inv hy] at h2
    exact (mul_smul _ _ _).trans ((congrArg _ h2).trans (smul_comm _ _ _))
  have hf : {c | (Function.support (ρ c) ∩ tsupport φ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hs
  have h2 (x : M) (hx : φ x ≠ 0) (c : M) (hc : c ∉ hf.toFinset) : ρ c x = 0 := by
    by_contra h
    exact hc (hf.mem_toFinset.2 ⟨x, h, subset_tsupport φ hx⟩)
  rw [Manifold.integral, dif_pos hn]
  refine (finsum_congr h1).trans ?_
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun c hc => by
      by_contra h
      refine hc (integral_eq_zero_of_ae (ae_of_all _ fun x => ?_))
      by_cases hx : φ x = 0
      · exact (congrArg _ hx).trans (smul_zero _)
      · exact (congrArg (· • φ x) (h2 x hx c h)).trans (zero_smul _ _),
    ← integral_finsetSum _ fun c _ => hi c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∑ c ∈ hf.toFinset, ρ c x • φ x = φ x
  by_cases hx : φ x = 0
  · simp [hx]
  · rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun c hc => by
        by_contra h
        exact hc (h2 x hx c h), ρ.sum_eq_one (mem_univ x), one_smul]

/-- The integral of a form of top degree on a compact manifold is that of its value on the frames
for the volume. -/
theorem IsOriented.integral_eq [CompactSpace M] (hT : T.IsOriented o)
    {α : (x : M) → TangentSpace I x [⋀^Fin n]→L[ℝ] W}
    (hα : Continuous fun x => α x fun i => T.frame i x) :
    Manifold.integral I o α = ∫ x, α x (fun i => T.frame i x) ∂T.volume :=
  hT.integral_eq_of_hasCompactSupport hα (.of_compactSpace _)

end FurtherProofs.InstantonKnot.MetricFrame
