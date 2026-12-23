/-
The spectral flow of the twisted operators does not depend on the metric.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.SmoothStar
import Canon.Lemmas.Gauge.TwistedSignature.Kernel
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Nearby
import Canon.Lemmas.SpectralFlow.EigenspaceMap

/-!
# The flow of a segment of coefficients for two metrics

Let `Φ` be a skew coefficient form such that the kernels at both ends of the segment `t • Φ` keep
their dimensions when the metric moves, as they do where the twisted complex is exact in degree
one. Then along a segment of metrics the spectral flow is locally constant, hence constant.

## Main results

* `Gauge.IsExactAtOne.hasConstantKernel`: the kernels of two metrics.
* `Gauge.isSpectralFlow_twistedSignature_iff`: the flows of two metrics.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {g gA gB : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

/-- The twisted complex of `Φ` is exact in degree one and a complex in degree zero. -/
def IsExactAtOne (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) : Prop :=
  (∀ f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] W, Manifold.IsSmoothForm (𝓡 3) f →
    Manifold.IsSmoothForm (𝓡 3) (twistedExtDeriv Φ f) →
      twistedExtDeriv Φ (twistedExtDeriv Φ f) = 0) ∧
  ∀ a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W, Manifold.IsSmoothForm (𝓡 3) a →
    twistedExtDeriv Φ a = 0 → ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧ a = twistedExtDeriv Φ f

variable (g o) in
/-- The kernel of an exact skew form has the dimension of the parallel functions. -/
theorem eigenCount_twistedSignature_zero_of_isExactAtOne (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (h : IsExactAtOne Φ) :
    SpectralFlow.eigenCount (twistedSignature Φ g o) {0} =
      finrank ℝ (LinearMap.ker (twistedExtDerivLinear Φ 0)) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  exact eigenCount_twistedSignature_zero (e := pairEmbed g o W) (T := pairOp g o Φ)
    finrank_euclideanSpace_fin pairEmbed_injective range_pairEmbed
    (fun v _ => (pairEmbed_pairOp hΦ.1 v).symm) (fun p q => sectionInner_pairOp hΦ p q)
    (fun _ _ hv hw => sectionInner_eq_zero_of_slots volume hv hw) h.1 h.2
    fun f hf => hasSmoothStar g o W _ _ f hf

variable (o) in
/-- The kernels of the operators of `Φ` have the same dimension for all metrics. -/
def HasConstantKernel
    (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) : Prop :=
  ∀ gA gB : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x),
    SpectralFlow.eigenCount (twistedSignature Φ gA o) {0} =
      SpectralFlow.eigenCount (twistedSignature Φ gB o) {0}

/-- **The kernels of two metrics** have the same dimension for an exact skew form. -/
theorem IsExactAtOne.hasConstantKernel (h : IsExactAtOne Φ)
    (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W) : HasConstantKernel o Φ := fun gA gB =>
  (eigenCount_twistedSignature_zero_of_isExactAtOne gA o hΦ h).trans
    (eigenCount_twistedSignature_zero_of_isExactAtOne gB o hΦ h).symm

omit [T2Space M] [CompactSpace M] in
/-- The kernels of the operators on sections have the same dimension for two metrics. -/
theorem eigenCount_pairOp_zero_eq (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (h : SpectralFlow.eigenCount (twistedSignature Φ gA o) {0} =
      SpectralFlow.eigenCount (twistedSignature Φ gB o) {0}) :
    SpectralFlow.eigenCount ((pairOp gA o Φ).toPMap ⊤) {0} =
      SpectralFlow.eigenCount ((pairOp gB o Φ).toPMap ⊤) {0} := by
  have e := fun g => SpectralFlow.eigenCount_eq_of_forall_eigenspace (s := {0}) (pairEmbed g o W)
    pairEmbed_injective fun μ _ => eigenspace_twistedSignature_eq_map (g := g) hΦ.1 μ
  exact (e gA).symm.trans (h.trans (e gB))

/-- The operators of the multiples of a form depend continuously on the multiple. -/
theorem eventually_norm_pairOp_smul_sub_le (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ∀ᶠ s in 𝓝[Icc 0 1] t, ∀ v : (pairCharts g o W).SmoothSection,
      ‖pairOp g o (s • Φ) v - pairOp g o (t • Φ) v‖ ≤
        ε * (‖v‖ + ‖pairOp g o (t • Φ) v‖) := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  have h := (pairRealisation g o W).eventually_norm_sub_le (zero_mem _) hΦ (zero_mem _)
    (a := fun r : ℝ => r) (b := fun _ : ℝ => (0 : ℝ)) continuous_id continuous_const (Icc 0 1) t hε
  simp only [zero_smul, zero_add, add_zero] at h
  exact h

variable (g o) in
/-- The flow of the operators on sections is that of the twisted operators. -/
theorem isSpectralFlow_pairOp_iff (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W) {n : ℤ} :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => twistedSignature (t • Φ) g o) 0 1 n ↔
      SpectralFlow.IsSpectralFlow (fun t : ℝ => (pairOp g o (t • Φ)).toPMap ⊤) 0 1 n := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  have h : ∀ m, SpectralFlow.IsSpectralFlow (fun t : ℝ => (pairOp g o (t • Φ)).toPMap ⊤) 0 1 m →
      SpectralFlow.IsSpectralFlow (fun t : ℝ => twistedSignature (t • Φ) g o) 0 1 m :=
    fun m hm => hm.of_eigenspace_eq_map_injective (pairEmbed g o W) pairEmbed_injective
      fun t μ => eigenspace_twistedSignature_eq_map (hΦ.1.const_smul t) μ
  refine ⟨fun hn => ?_, h n⟩
  obtain ⟨m, hm⟩ := SpectralFlow.exists_isSpectralFlow_of_regularOperator
    (T := fun t => pairOp g o (t • Φ)) zero_le_one LinearMap.id (fun _ _ h => h)
    (D := fun t => (pairOp g o (t • Φ)).toPMap ⊤) (fun t _ μ => (Submodule.map_id _).symm)
    (fun t _ => (isDirac_pairOp (Submodule.smul_mem _ t hΦ)).regularOperator)
    fun t _ ε hε => eventually_norm_pairOp_smul_sub_le hΦ t hε
  rwa [hn.unique (h m hm)]

/-- Along a segment of metrics the flow is locally constant. -/
theorem eventually_isSpectralFlow_segmentMetric (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (h0 : HasConstantKernel o
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)))
    (h1 : HasConstantKernel o Φ) (u₀ : Icc (0 : ℝ) 1) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => twistedSignature (t • Φ) (Manifold.segmentMetric gA gB u₀) o) 0 1 n) :
    ∀ᶠ u in 𝓝 u₀, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => twistedSignature (t • Φ) (Manifold.segmentMetric gA gB u) o) 0 1 n := by
  let _ := fun u : Icc (0 : ℝ) 1 =>
    (pairCharts (Manifold.segmentMetric gA gB u) o W).normedAddCommGroup volume
  let _ := fun u : Icc (0 : ℝ) 1 =>
    (pairCharts (Manifold.segmentMetric gA gB u) o W).innerProductSpace volume
  have hs : ∀ t : ℝ, t • Φ ∈ skewCoefficients (𝓡 3) M W := fun t => Submodule.smul_mem _ t hΦ
  have key := SpectralFlow.eventually_isSpectralFlow_nearby (l := 𝓝 u₀) zero_le_one
    (T := fun t => pairOp (Manifold.segmentMetric gA gB u₀) o (t • Φ))
    (fun t _ => (isDirac_pairOp (hs t)).regularOperator)
    (fun t _ ε hε => eventually_norm_pairOp_smul_sub_le hΦ t hε)
    (fun u => pairTransfer (Manifold.segmentMetric gA gB u₀) (Manifold.segmentMetric gA gB u) o W)
    (fun u t => pairOp (Manifold.segmentMetric gA gB u) o (t • Φ))
    (Eventually.of_forall fun u t _ => (isDirac_pairOp (hs t)).regularOperator)
    (Eventually.of_forall fun u t _ ε hε => eventually_norm_pairOp_smul_sub_le hΦ t hε)
    (fun ε hε => eventually_isNearIsometry_pairTransfer gA gB o W u₀ hε)
    (fun t ht ε hε => ?_)
    (Eventually.of_forall fun u =>
      ⟨eigenCount_pairOp_zero_eq (hs 0) (by rw [zero_smul]; exact h0 _ _),
        eigenCount_pairOp_zero_eq (hs 1) (by rw [one_smul]; exact h1 _ _)⟩)
    ((isSpectralFlow_pairOp_iff _ o hΦ).1 hn)
  · exact key.mono fun u hu => (isSpectralFlow_pairOp_iff _ o hΦ).2 hu
  · have hev := eventually_norm_pairOp_sub_le (gA := gA) (gB := gB) (o := o) hΦ u₀
      (⟨t, ht⟩ : Icc (0 : ℝ) 1) hε
    rw [nhds_prod_eq, eventually_prod_iff] at hev
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
    refine ⟨Subtype.val '' {w : Icc (0 : ℝ) 1 | pb w}, (map_nhds_subtype_val
      (⟨t, ht⟩ : Icc (0 : ℝ) 1)).ge (image_mem_map hpb), hpa.mono fun u hu s hs v => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hs
    exact hab hu hw v

variable (gA gB o) in
/-- **The flows of two metrics agree.** -/
theorem isSpectralFlow_twistedSignature_iff (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (h0 : HasConstantKernel o
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)))
    (h1 : HasConstantKernel o Φ) {n : ℤ} :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => twistedSignature (t • Φ) gA o) 0 1 n ↔
      SpectralFlow.IsSpectralFlow (fun t : ℝ => twistedSignature (t • Φ) gB o) 0 1 n := by
  have hex : ∀ u : Icc (0 : ℝ) 1, ∃ m, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => twistedSignature (t • Φ) (Manifold.segmentMetric gA gB u) o) 0 1 m :=
    fun u => by
      let _ := (pairCharts (Manifold.segmentMetric gA gB u) o W).normedAddCommGroup volume
      let _ := (pairCharts (Manifold.segmentMetric gA gB u) o W).innerProductSpace volume
      obtain ⟨m, hm⟩ := (pairRealisation (Manifold.segmentMetric gA gB u) o W).exists_segmentFlow
        (zero_mem _) hΦ
      exact ⟨m, by simpa [IsSegmentFlow] using hm⟩
  choose f hf using hex
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun u =>
    (eventually_isSpectralFlow_segmentMetric hΦ h0 h1 u (hf u)).mono fun v hv => (hf v).unique hv
  have e := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hA := hf ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hB := hf ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [Manifold.segmentMetric_zero, e] at hA
  rw [Manifold.segmentMetric_one] at hB
  exact ⟨fun h => h.unique hA ▸ hB, fun h => h.unique hB ▸ hA⟩

end Gauge

end
