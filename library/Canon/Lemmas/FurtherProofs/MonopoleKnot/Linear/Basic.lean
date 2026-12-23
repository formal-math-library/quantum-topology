/-
The linearised Seiberg-Witten equations on square-integrable pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family

/-!
# The linearised equations on square-integrable pairs

For any metric the linearised Seiberg-Witten equations with gauge fixing are an operator on the
pairs of class `L²_1`, and the derivative of the perturbations is one on the square-integrable
pairs.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.IsEquationDeriv G u D`: the linearised equations for the
  metric `G` at the pair `u`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsTermDeriv P l u B`: the derivative of the
  perturbations of the family `P`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

/-- For the metric `G` the operator `D` is the linearised equation with gauge fixing at the
pair `u`. -/
def IsEquationDeriv (S : SpincBundle T) (G : T.Stretch) (u : M → PairSpace)
    (D : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume) : Prop :=
  ∀ (J : S.pairs.jets) (w : M → PairSpace), S.pairs.IsJet J.1 w → ∀ᵐ x ∂T.volume,
    D J x = (S.stretch G).linearisation (stretchPair G u) (stretchPair G w) x

/-- For the parameter `l` the operator `B` is the derivative of the perturbations of the family at
the pair `u`. -/
def Family.IsTermDeriv {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : S.Family Λ) (l : Λ) (u : M → PairSpace)
    (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume) : Prop :=
  ∀ (J : S.pairs.jets) (w : M → PairSpace), S.pairs.IsJet J.1 w → ∀ᵐ x ∂T.volume,
    HasDerivAt (fun s : ℝ => P.term l (u + s • w) x) (B (S.pairs.jetValue J) x) 0

end FurtherProofs.MonopoleKnot.SpincBundle
