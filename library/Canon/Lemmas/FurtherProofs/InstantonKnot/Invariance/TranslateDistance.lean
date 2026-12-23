/-
The distance of two sums of a solution and of small variations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Slice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# The distance of translates

If the variations of class `L²_1` lie in `L⁴` then the distance of two solutions, both sums of one
field and of variations, is bounded by the distance of the variations.

## Main results

* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.edist_le_of_isTranslate`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [Zero Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {K : Set (Λ × (M → V))}

/-- **The distance of two translates** of one field. -/
theorem edist_le_of_isTranslate {C : ℝ≥0} (hC : 𝒯.bundle.IsEmbedded C) {z : Λ × (M → V)}
    {x x' : Λ × 𝒯.bundle.jets} {y y' : P.SolutionSpace K}
    (h : 𝒯.IsTranslate z x (y.parameter, y.field))
    (h' : 𝒯.IsTranslate z x' (y'.parameter, y'.field)) :
    edist y y' ≤ (max 1 C : ℝ≥0) * edist x x' := by
  obtain ⟨w, hw, hy⟩ := h
  obtain ⟨w', hw', hy'⟩ := h'
  have h1 : (fun p => y.field p - y'.field p) =ᵐ[T.volume]
      fun p => 𝒯.inclusion (𝒯.bundle.jetValue (x.2 - x'.2) p) := by
    have h2 := congrArg Prod.snd hy
    have h3 := congrArg Prod.snd hy'
    dsimp only at h2 h3
    filter_upwards [(hw.sub hw').fst_ae_eq] with p hp
    refine Eq.trans ?_ (congrArg 𝒯.inclusion hp).symm
    rw [h2, h3]
    exact (add_sub_add_left_eq_sub _ _ _).trans (map_sub 𝒯.inclusion _ _).symm
  have h2 (q : ℝ≥0∞) : eLpNorm (fun p => y.field p - y'.field p) q T.volume =
      eLpNorm (𝒯.bundle.jetValue (x.2 - x'.2)) q T.volume :=
    (eLpNorm_congr_ae h1).trans
      (eLpNorm_congr_norm_ae (ae_of_all _ fun p => 𝒯.inclusion.norm_map _))
  have h3 : AEStronglyMeasurable (fun p => y.field p - y'.field p) T.volume :=
    (𝒯.inclusion.toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)).congr h1.symm
  have h4 : ‖x.2 - x'.2‖ₑ ≤ edist x x' := (edist_eq_enorm_sub _ _).symm.trans_le (le_max_right _ _)
  have h5 : (1 : ℝ≥0∞) ≤ (max 1 C : ℝ≥0) := ENNReal.coe_le_coe.2 (le_max_left _ _)
  rw [edist_def, MetricFrame.sectionDist_eq h3, h2, h2]
  refine max_le ?_ (max_le ?_ ((hC _).trans (mul_le_mul'
    (ENNReal.coe_le_coe.2 (le_max_right _ _)) h4)))
  · have h6 : edist y.parameter y'.parameter = edist x.1 x'.1 :=
      (congrArg₂ edist (congrArg Prod.fst hy) (congrArg Prod.fst hy')).trans (edist_add_left _ _ _)
    rw [h6]
    exact (le_max_left _ _).trans (le_mul_of_one_le_left' h5)
  · refine (Lp.enorm_def _).symm.trans_le (le_trans ?_ (h4.trans (le_mul_of_one_le_left' h5)))
    exact enorm_le_iff_norm_le.2 (MetricBundle.norm_jetValue_le _)

end FurtherProofs.InstantonKnot.Problem.SolutionSpace
