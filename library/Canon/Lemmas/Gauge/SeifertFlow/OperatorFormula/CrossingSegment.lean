/-
The flow along a segment of coefficient forms with one crossing.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.FreeSegment
import Canon.Lemmas.SpectralFlow.StretchedCrossing

/-!
# Segments with one crossing

On a segment of coefficient forms without curvature on the field let the horizontal part be
constant and let the fibre and the horizontal part have a common kernel at the middle only. If it
is spanned by two spaces on which the fibre part grows by `k` and by `-k`, then for small
stretchings of the field the flow is the difference of their dimensions.

## Main results

* `Gauge.FibreData.eventually_isSegmentFlow_crossing`: the flow of one crossing.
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

/-- **One crossing.** -/
theorem eventually_isSegmentFlow_crossing
    {Φ₀ Φ₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (h₀ : Φ₀ ∈ skewCoefficients (𝓡 3) M W) (h₁ : Φ₁ ∈ skewCoefficients (𝓡 3) M W)
    (hF : ∀ (t : ℝ) (x : M) (v : TangentSpace (𝓡 3) x),
      twistedCurvature (Φ₀ + t • (Φ₁ - Φ₀)) x (D.field x) v = 0)
    (hC : ∀ t : ℝ, (D.circleCalculus (hF t)
      (h₀.1.add ((h₁.1.sub h₀.1).const_smul t))).IsStarInvariant)
    (hconst : ∀ t : ℝ, D.horizontalOp (hF t) (h₀.1.add ((h₁.1.sub h₀.1).const_smul t)) =
      D.horizontalOp (hF 0) (h₀.1.add ((h₁.1.sub h₀.1).const_smul 0)))
    {U U' : Submodule ℝ (pairCharts g o W).SmoothSection} [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ U'] {k : ℝ} (hk : 0 < k)
    (hU : ∀ v ∈ U,
      D.fibreOp (hF (1 / 2)) (h₀.1.add ((h₁.1.sub h₀.1).const_smul (1 / 2))) v = 0 ∧
      D.horizontalOp (hF (1 / 2)) (h₀.1.add ((h₁.1.sub h₀.1).const_smul (1 / 2))) v = 0 ∧
      D.fibreOp (hF 1) (h₀.1.add ((h₁.1.sub h₀.1).const_smul 1)) v -
        D.fibreOp (hF 0) (h₀.1.add ((h₁.1.sub h₀.1).const_smul 0)) v = k • v)
    (hU' : ∀ v ∈ U',
      D.fibreOp (hF (1 / 2)) (h₀.1.add ((h₁.1.sub h₀.1).const_smul (1 / 2))) v = 0 ∧
      D.horizontalOp (hF (1 / 2)) (h₀.1.add ((h₁.1.sub h₀.1).const_smul (1 / 2))) v = 0 ∧
      D.fibreOp (hF 1) (h₀.1.add ((h₁.1.sub h₀.1).const_smul 1)) v -
        D.fibreOp (hF 0) (h₀.1.add ((h₁.1.sub h₀.1).const_smul 0)) v = -k • v)
    (hker : ∀ v,
      D.fibreOp (hF (1 / 2)) (h₀.1.add ((h₁.1.sub h₀.1).const_smul (1 / 2))) v = 0 →
      D.horizontalOp (hF (1 / 2)) (h₀.1.add ((h₁.1.sub h₀.1).const_smul (1 / 2))) v = 0 →
      v ∈ U ⊔ U')
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 → ∀ v,
      D.fibreOp (hF t) (h₀.1.add ((h₁.1.sub h₀.1).const_smul t)) v = 0 → v = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSegmentFlow (g₂ ε) o Φ₀ Φ₁ ((finrank ℝ U : ℤ) - finrank ℝ U') := by
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let seg : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W) :=
    fun t => Φ₀ + t • (Φ₁ - Φ₀)
  have hs : ∀ t, seg t ∈ skewCoefficients (𝓡 3) M W := fun t =>
    add_mem h₀ (Submodule.smul_mem _ _ (sub_mem h₁ h₀))
  have hseg : ∀ t, seg t = seg 0 + t • (seg 1 - seg 0) := fun t => by simp only [seg]; module
  exact SpectralFlow.eventually_isSpectralFlow_of_crossing
    (A := fun t => D.fibreOp (hF t) (hs t).1) (H := fun t => D.horizontalOp (hF t) (hs t).1)
    (R := D.curvatureOp (hF 0) (hs 0).1) (T := fun ε t => D.stretchedOp (hF t) (hs t).1 ε)
    (fun t => D.fibreOp_segment (hF t) (hs t).1 (hF 0) (hs 0).1 (hF 1) (hs 1).1 (hseg t))
    hconst
    (fun ε hε t => (D.stretchedOp_eq (hF t) (hs t).1 (hC t) hε).trans (by
      rw [D.curvatureOp_eq (hF t) (hs t).1 (hF 0) (hs 0).1]))
    (fun t v => D.inner_fibreOp_horizontalOp (hF t) (hs t).1 (hg (1 / 2) one_half_pos)
      one_half_pos one_half_lt_one (hs t) (hC t) v)
    (fun ε hε => D.exists_norm_stretchedOp_sub_le hg (hs 0) (hs 1) (hF 0) (hF 1) hε)
    (D.exists_sectionInner_curvatureOp_le (hF 0) (hs 0).1 volume)
    (fun ε hε t r => D.regularOperator_stretchedOp_add_smul (hF t) (hs t).1 (hg ε hε) hε (hs t) r)
    hk hU hU' hker (fun t ht ht' v h _ => hne t ht ht' v h)
    (fun ε hε => ⟨(pairEmbed (g₂ ε) o W).comp
      (D.stretchEquiv (hF 0) (hs 0).1 (g₂ ε) hε.ne').toLinearMap,
      pairEmbed_injective.comp (LinearEquiv.injective _), fun t μ =>
        D.eigenspace_twistedSignature_eq_map_stretchEquiv hg (hF t) (hs t).1 (hF 0) (hs 0).1 hε μ⟩)

end Gauge.FibreData

end
