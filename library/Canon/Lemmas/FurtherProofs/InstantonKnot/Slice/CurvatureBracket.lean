/-
The bracket of the self-dual curvature of an approximate solution and a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CurvatureBracket

/-!
# The curvature of approximate solutions

Let the self-dual curvature of a connection be the sum of a bounded form and of one which is small
in `L^(12/5)`.  Then its bracket with a section is bounded in `L²` by the covariant derivative of the
section.  This is the assumption on the curvature in the construction of slices.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCovariantJet.eLpNorm_curvatureBracket_le`: the
  bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsSobolevPiece selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A ζ f : M → FormSpace}
  {η : M → ℍ[ℝ]} {S C L κ : ℝ≥0}

/-- **The bracket of the curvature of an approximate solution** and a section. -/
theorem IsCovariantJet.eLpNorm_curvatureBracket_le (hη : F.IsCovariantJet A η ζ)
    (hS : IsSobolevPiece I T.frame univ S) (hA : ∀ x i, (A x i).re = 0)
    (hC : eLpNorm η 2 T.volume ≤ C * eLpNorm ζ 2 T.volume) (hf : AEStronglyMeasurable f T.volume)
    (hL : ∀ x, ‖selfDualForm (F.selfDualCurvature A) x - f x‖ ≤ L)
    (hκ : eLpNorm f (12 / 5) T.volume ≤ κ) : eLpNorm (F.curvatureBracket A η) 2 T.volume ≤
      (2 * (L * C + (S + 1) ^ 2 * (C + 3) * κ) : ℝ≥0) * eLpNorm ζ 2 T.volume +
        (2 * ((S + 1) ^ 2 * (C + 3) * κ) : ℝ≥0) * eLpNorm ζ 4 T.volume :=
  PropertyP.eLpNorm_selfDualForm_lie_le hη.memLp.1 (hη.eLpNorm_four_le hS hA)
    (hη.eLpNorm_twelve_le hS hA) hC hf hL hκ

end FurtherProofs.InstantonKnot.QuaternionBundle
