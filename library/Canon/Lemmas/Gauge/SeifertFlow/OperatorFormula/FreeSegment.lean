/-
The flow along a segment of coefficient forms without common kernels.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Affine
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Regular
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.Parts
import Canon.Lemmas.SpectralFlow.StretchedInjective

/-!
# Free segments

On a manifold with a unit field let the coefficient forms of a segment have no curvature on the
field and let their fibre parts be injective. Then for small stretchings of the field
the twisted operators of the segment have no spectral flow.

## Main results

* `Gauge.FibreData.exists_norm_stretchedOp_sub_le`: the bound.
* `Gauge.FibreData.eigenspace_twistedSignature_eq_map_stretchEquiv`: the eigenvectors.
* `Gauge.FibreData.eventually_isSegmentFlow_zero`: no flow.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.FibreData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (D : FibreData g o)
  {g₂ : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  (hg : ∀ ε, 0 < ε → D.IsStretched (g₂ ε) ε)
include hg

omit hg in
/-- The twisted operators of two skew forms differ by a bounded map. -/
theorem exists_norm_pairOp_sub_le
    (g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hs : Φ ∈ skewCoefficients (𝓡 3) M W) (hs' : Ψ ∈ skewCoefficients (𝓡 3) M W) :
    letI := (pairCharts g' o W).normedAddCommGroup volume
    letI := (pairCharts g' o W).innerProductSpace volume
    ∃ C, 0 ≤ C ∧ ∀ v, ‖pairOp g' o Ψ v - pairOp g' o Φ v‖ ≤ C * ‖v‖ := by
  let _ := (pairCharts g' o W).normedAddCommGroup volume
  let _ := (pairCharts g' o W).innerProductSpace volume
  obtain ⟨C₁, hC₁⟩ := (pairRealisation g' o W).exists_bound _ hs'
  obtain ⟨C₀, hC₀⟩ := (pairRealisation g' o W).exists_bound _ hs
  refine ⟨|C₁| + |C₀|, by positivity, fun v => ?_⟩
  rw [add_mul, ← sub_sub_sub_cancel_right _ _ (pairOp g' o 0 v)]
  exact (norm_sub_le _ _).trans (add_le_add
    ((hC₁ v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
    ((hC₀ v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))))

/-- The norm of a stretched section. -/
theorem norm_stretchSection_sq
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ x (D.field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) {ε : ℝ} (hε : 0 < ε)
    (p : (pairCharts g o W).SmoothSection) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    letI := (pairCharts (g₂ ε) o W).normedAddCommGroup volume
    letI := (pairCharts (g₂ ε) o W).innerProductSpace volume
    ‖D.stretchSection hF hΦ (g₂ ε) ε p‖ ^ 2 = ε * ‖p‖ ^ 2 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let _ := (pairCharts (g₂ ε) o W).normedAddCommGroup volume
  let _ := (pairCharts (g₂ ε) o W).innerProductSpace volume
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact D.sectionInner_stretchSection hF hΦ (hg ε hε) hε volume p p

/-- Stretched operators of two coefficient forms differ by a bounded map. -/
theorem exists_norm_stretchedOp_sub_le
    {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hs : Φ ∈ skewCoefficients (𝓡 3) M W) (hs' : Ψ ∈ skewCoefficients (𝓡 3) M W)
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ x (D.field x) v = 0)
    (hF' : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Ψ x (D.field x) v = 0)
    {ε : ℝ} (hε : 0 < ε) :
    letI := (pairCharts g o W).normedAddCommGroup volume
    letI := (pairCharts g o W).innerProductSpace volume
    ∃ C, ∀ v, ‖D.stretchedOp hF' hs'.1 ε v - D.stretchedOp hF hs.1 ε v‖ ≤ C * ‖v‖ := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let _ := (pairCharts (g₂ ε) o W).normedAddCommGroup volume
  let _ := (pairCharts (g₂ ε) o W).innerProductSpace volume
  obtain ⟨C, hC0, hC⟩ := exists_norm_pairOp_sub_le (g₂ ε) (o := o) hs hs'
  refine ⟨C, fun v => ?_⟩
  set j := D.stretchSection hF hs.1 (g₂ ε) ε
  have e : ∀ p, ‖j p‖ ^ 2 = ε * ‖p‖ ^ 2 := D.norm_stretchSection_sq hg hF hs.1 hε
  have k₀ : j (D.stretchedOp hF hs.1 ε v) = pairOp (g₂ ε) o Φ (j v) :=
    (D.pairOp_stretchSection hF hs.1 (hg ε hε) hε v).symm
  have k₁ : j (D.stretchedOp hF' hs'.1 ε v) = pairOp (g₂ ε) o Ψ (j v) :=
    (D.pairOp_stretchSection hF' hs'.1 (hg ε hε) hε v).symm
  have h := hC (j v)
  rw [← k₁, ← k₀, ← map_sub] at h
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_left ?_ hε)
  rw [← e, mul_pow, ← mul_assoc, mul_comm ε, mul_assoc, ← e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The eigenvectors for the stretched metric are the stretched eigenvectors. -/
theorem eigenspace_twistedSignature_eq_map_stretchEquiv
    {Φ Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Φ x (D.field x) v = 0)
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hF' : ∀ (x : M) (v : TangentSpace (𝓡 3) x), twistedCurvature Ψ x (D.field x) v = 0)
    (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ) {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    SpectralFlow.eigenspace (twistedSignature Φ (g₂ ε) o) μ =
      (SpectralFlow.eigenspace ((D.stretchedOp hF hΦ ε).toPMap ⊤) μ).map
        ((pairEmbed (g₂ ε) o W).comp (D.stretchEquiv hF' hΨ (g₂ ε) hε.ne').toLinearMap) := by
  rw [eigenspace_twistedSignature_eq_map hΦ, Submodule.map_comp]
  congr 1
  ext q
  obtain ⟨p, rfl⟩ := (D.stretchEquiv hF' hΨ (g₂ ε) hε.ne').surjective q
  have k : pairOp (g₂ ε) o Φ (D.stretchEquiv hF' hΨ (g₂ ε) hε.ne' p) =
      D.stretchEquiv hF' hΨ (g₂ ε) hε.ne' (D.stretchedOp hF hΦ ε p) :=
    D.pairOp_stretchSection hF hΦ (hg ε hε) hε p
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  let _ := (pairCharts (g₂ ε) o W).normedAddCommGroup volume
  let _ := (pairCharts (g₂ ε) o W).innerProductSpace volume
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  erw [SpectralFlow.mem_eigenspace_toPMap_iff, SpectralFlow.mem_eigenspace_toPMap_iff]
  rw [k, ← map_smul, LinearEquiv.injective _ |>.eq_iff]

/-- **No common kernel, no flow.** -/
theorem eventually_isSegmentFlow_zero
    {Φ₀ Φ₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (h₀ : Φ₀ ∈ skewCoefficients (𝓡 3) M W) (h₁ : Φ₁ ∈ skewCoefficients (𝓡 3) M W)
    (hF : ∀ (t : ℝ) (x : M) (v : TangentSpace (𝓡 3) x),
      twistedCurvature (Φ₀ + t • (Φ₁ - Φ₀)) x (D.field x) v = 0)
    (hC : ∀ t : ℝ, (D.circleCalculus (hF t)
      (h₀.1.add ((h₁.1.sub h₀.1).const_smul t))).IsStarInvariant)
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, D.fibreOp (hF t)
      (h₀.1.add ((h₁.1.sub h₀.1).const_smul t)) v = 0 → v = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSegmentFlow (g₂ ε) o Φ₀ Φ₁ 0 := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let seg : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W) :=
    fun t => Φ₀ + t • (Φ₁ - Φ₀)
  have hs : ∀ t, seg t ∈ skewCoefficients (𝓡 3) M W := fun t =>
    add_mem h₀ (Submodule.smul_mem _ _ (sub_mem h₁ h₀))
  have hseg : ∀ t, seg t = seg 0 + t • (seg 1 - seg 0) := fun t => by simp only [seg]; module
  refine SpectralFlow.eventually_isSpectralFlow_of_injective
    (A := fun t => D.fibreOp (hF t) (hs t).1) (H := fun t => D.horizontalOp (hF t) (hs t).1)
    (R := D.curvatureOp (hF 0) (hs 0).1) (T := fun ε t => D.stretchedOp (hF t) (hs t).1 ε)
    (fun t => D.fibreOp_segment (hF t) (hs t).1 (hF 0) (hs 0).1 (hF 1) (hs 1).1 (hseg t))
    (fun t => D.horizontalOp_segment (hF t) (hs t).1 (hF 0) (hs 0).1 (hF 1) (hs 1).1 (hseg t))
    (fun ε hε t => (D.stretchedOp_eq (hF t) (hs t).1 (hC t) hε).trans (by
      rw [D.curvatureOp_eq (hF t) (hs t).1 (hF 0) (hs 0).1]))
    (fun t v => D.inner_fibreOp_horizontalOp (hF t) (hs t).1 (hg (1 / 2) one_half_pos)
      one_half_pos one_half_lt_one (hs t) (hC t) v)
    (fun ε hε => D.exists_norm_stretchedOp_sub_le hg (hs 0) (hs 1) (hF 0) (hF 1) hε)
    (D.exists_sectionInner_curvatureOp_le (hF 0) (hs 0).1 volume)
    (fun ε hε t r => D.regularOperator_stretchedOp_add_smul (hF t) (hs t).1 (hg ε hε) hε (hs t) r)
    hker
    (fun ε hε => ⟨(pairEmbed (g₂ ε) o W).comp
      (D.stretchEquiv (hF 0) (hs 0).1 (g₂ ε) hε.ne').toLinearMap,
      pairEmbed_injective.comp (LinearEquiv.injective _), fun t μ =>
        D.eigenspace_twistedSignature_eq_map_stretchEquiv hg (hF t) (hs t).1 (hF 0) (hs 0).1 hε μ⟩)

end Gauge.FibreData

end
