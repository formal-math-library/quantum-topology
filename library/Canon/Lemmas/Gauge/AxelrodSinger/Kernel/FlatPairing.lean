/-
The pairing by the volume of tuples of forms supported in one chart.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.CutIntegral

/-!
# The pairing of tuples in a chart and a frame

The inner product of two tuples of forms at a point is that of their components in any orthogonal
frame of the tuples, read in the orthonormal frame of any chart.  So the pairing by the volume of
two smooth tuples, one of them supported in a chart where a frame is defined, is an integral over
the coordinates.

## Main results

* `Gauge.AxelrodSinger.flatInner_eq_tupleReading`: the inner product at a point.
* `Gauge.AxelrodSinger.volumeIntegral_flatInner_eq_integral`: the pairing.
-/

open Set Filter MeasureTheory Manifold Gauge.AxelrodSinger.Parametrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {d : ℕ} {Fr : FlatFrames d M} {x₁ c : M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- An orthogonal matrix of changes keeps the sum of the inner products. -/
theorem sum_inner_change {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x : M}
    (hx : x ∈ Fr.nhds x₁) (u w : Fin d → V) :
    ∑ a, ⟪∑ b, Fr.change x₁ x a b • u b, ∑ e, Fr.change x₁ x a e • w e⟫ = ∑ b, ⟪u b, w b⟫ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single b (fun e _ he => ?_) (by simp)]
  · simp only [← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ a, Fr.change x₁ x a b * Fr.change x₁ x a b = 1 by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Fr.transpose_mul _ _ hx) b) b, one_mul]
  · simp only [← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ a, Fr.change x₁ x a b * Fr.change x₁ x a e = 0 by
      simpa [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm he)]
        using congrFun (congrFun (Fr.transpose_mul _ _ hx) b) e, zero_mul]

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- The inner product at a point in a frame of the tuples and a chart. -/
theorem flatInner_eq_tupleReading (u w : ∀ x : M, Fin d → FormsAt 3 x) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (hx₁ : x ∈ Fr.nhds x₁) :
    flatInner g o u w x = ∑ a, ⟪tupleReading g o Fr x₁ c u a (extChartAt (𝓡 3) c x),
      tupleReading g o Fr x₁ c w a (extChartAt (𝓡 3) c x)⟫ := by
  have hread : ∀ (s : ∀ x : M, Fin d → FormsAt 3 x) a,
      tupleReading g o Fr x₁ c s a (extChartAt (𝓡 3) c x) =
        ∑ b, Fr.change x₁ x a b • pointCoeff (positiveFrameMap g o c x) (s x b) := fun s a => by
    simp only [tupleReading, DiracSystem.SectionCharts.reading]
    rw [(extChartAt (𝓡 3) c).left_inv hx]
    show pointCoeff (positiveFrameMap g o c x) (Fr.act x₁ x (s x) a) = _
    rw [FlatFrames.act_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
  simp only [hread]
  rw [sum_inner_change hx₁, flatInner_eq u w hx]

/-- **The pairing of a tuple supported in the chart and the frame is an integral over the
coordinates.** -/
theorem volumeIntegral_flatInner_eq_integral (p q : (flatCharts g o Fr).sections)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hCT : C ⊆ (extChartAt (𝓡 3) c).target ∩
      (extChartAt (𝓡 3) c).symm ⁻¹' (Fr.nhds x₁ : Set M))
    (hp : ∀ x ∉ (extChartAt (𝓡 3) c).symm '' C, flatTuple p x = 0)
    {f : Fin d → EuclideanSpace ℝ (Fin 3) → FormCoeff.Coeff 3}
    (hf : ∀ z ∈ C, ∀ a, tupleReading g o Fr x₁ c (flatTuple p) a z = f a z)
    (hf0 : ∀ z ∉ C, ∀ a, f a z = 0) :
    volumeIntegral g o (flatInner g o (flatTuple p) (flatTuple q)) =
      ∫ z, hodgeDensity g o c z * ∑ a, ⟪f a z, tupleReading g o Fr x₁ c (flatTuple q) a z⟫ := by
  set φ := extChartAt (𝓡 3) c
  set h := flatInner g o (flatTuple p) (flatTuple q) with hh
  have hK : IsCompact (φ.symm '' C) :=
    hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono (hCT.trans inter_subset_left))
  have h0 : ∀ x ∉ φ.symm '' C, h x = 0 := fun x hx => by simp [hh, flatInner, hp x hx]
  have hread : EqOn (fun z => h (φ.symm z) * |(positiveFrameInChart g o c z).det|⁻¹)
      (fun z => hodgeDensity g o c z *
        ∑ a, ⟪f a z, tupleReading g o Fr x₁ c (flatTuple q) a z⟫) φ.target := fun z hz => by
    by_cases hzC : z ∈ C
    · simp only [hh]
      rw [flatInner_eq_tupleReading (Fr := Fr) (x₁ := x₁) (c := c) _ _ (φ.map_target hz)
        (hCT hzC).2, φ.right_inv hz, mul_comm]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => by rw [hf z hzC a])
    · have : φ.symm z ∉ φ.symm '' C := by
        rintro ⟨w, hw, he⟩
        exact hzC (φ.symm.injOn (hCT hw).1 hz he ▸ hw)
      simp [h0 _ this, hf0 z hzC]
  have hint : IntegrableOn (fun z => h (φ.symm z) * |(positiveFrameInChart g o c z).det|⁻¹)
      φ.target := by
    obtain ⟨hρ, -⟩ := contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
    have hc : ContinuousOn (fun z => h (φ.symm z) * hodgeDensity g o c z) C :=
      (((continuous_flatInner p q).comp_continuousOn (continuousOn_extChartAt_symm c)).mul
        hρ.continuousOn).mono (hCT.trans inter_subset_left)
    refine (hc.integrableOn_compact hC).of_forall_sdiff_eq_zero
      (measurableSet_extChartAt_target (𝓡 3) c) fun z hz => ?_
    have : φ.symm z ∉ φ.symm '' C := by
      rintro ⟨w, hw, he⟩
      exact hz.2 (φ.symm.injOn (hCT hw).1 hz.1 he ▸ hw)
    simp [h0 _ this]
  have h1 := hasVolumeIntegral_of_chart (g := g) (o := o) hK.isClosed
    (image_subset_iff.2 fun z hz => φ.map_target (hCT hz).1) h0 hint
  rw [(hasVolumeIntegral_of_continuous (continuous_flatInner p q)).unique h1,
    setIntegral_congr_fun (measurableSet_extChartAt_target (𝓡 3) c) hread]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  simp [hf0 z fun h' => hz (hCT h').1]

end Gauge.AxelrodSinger

end
