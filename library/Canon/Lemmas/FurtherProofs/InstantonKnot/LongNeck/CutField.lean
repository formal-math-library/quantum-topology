/-
Fields of linear maps commute with cutting off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cut

/-!
# Fields of linear maps and cutting off

Two manifolds share a part, and fields of linear maps over both agree there.  Then they commute with
cutting off square integrable functions on this part.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.cutLp_fieldMulL`
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- **Fields which agree where the cut-off lives** commute with cutting off. -/
theorem cutLp_fieldMulL {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (h : T'.IsSharedCutoff T j δ χ χ')
    {Y : M → W →L[ℝ] W'} {Y' : N → W →L[ℝ] W'} (hY : MemLp Y ∞ T.volume)
    (hY' : MemLp Y' ∞ T'.volume) (hYY' : ∀ x ∈ j.source, χ x ≠ 0 → Y' x = Y (j x))
    (f : Lp W 2 T.volume) :
    h.cutLp W' (fieldMulL T.volume Y hY f) = fieldMulL T'.volume Y' hY' (h.cutLp W f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp (fieldMulL T.volume Y hY f),
    h.toIsIdentification.ae_comp (coeFn_fieldMulL hY f), coeFn_fieldMulL hY' (h.cutLp W f),
    h.coeFn_cutLp f] with x h1 h2 h3 h4
  rw [h1, h3, h4, map_smul]
  by_cases hx : χ x = 0
  · rw [hx, zero_smul, zero_smul]
  · have hxj : x ∈ j.source := by
      by_contra hxj
      exact hx (h.eq_zero hxj)
    rw [h2 hxj, hYY' x hxj hx]

end FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff
