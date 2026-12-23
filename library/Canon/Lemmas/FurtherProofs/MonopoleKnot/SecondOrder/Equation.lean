/-
The Seiberg-Witten equations on pairs of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Polynomial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# The Seiberg-Witten equations on pairs of class `L²_2`

Near a pair which is bounded with its derivative, the Seiberg-Witten equations with gauge fixing are
a quadratic polynomial from the variations of class `L²_2` to the sections of class `L²_1`.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.secondEquation`: the polynomial.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.contDiff_secondEquation`: the polynomial is smooth.
* `FurtherProofs.MonopoleKnot.SpincBundle.coeFn_jetValue_secondEquation`: its values.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsSobolevPiece)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {u w : M → PairSpace} {C : ℝ≥0}
  (hC : IsSobolevPiece I T.frame univ C) (hu : S.pairs.IsBounded u)

/-- **The Seiberg-Witten equations with gauge fixing** near the pair `u`, less their value at
`u`. -/
def secondEquation : S.pairs.secondJets → S.targets.jets :=
  S.isParallelSymbol_pairSymbol.secondPolynomial S.isParallelPairing_pairProduct hC hu

theorem contDiff_secondEquation : ContDiff ℝ ∞ (secondEquation hC hu) :=
  S.isParallelSymbol_pairSymbol.contDiff_secondPolynomial _ hC hu

/-- **The values of the polynomial** at smooth variations. -/
theorem coeFn_jetValue_secondEquation {J : S.pairs.secondJets} (hJ : S.pairs.IsSecondJet J.1 w) :
    S.targets.jetValue (secondEquation hC hu J) =ᵐ[T.volume] fun x =>
      S.equation (fun y => u y + w y) x + fixing T u w x - S.equation u x := by
  filter_upwards [S.isParallelSymbol_pairSymbol.coeFn_jetValue_secondPolynomial
    S.isParallelPairing_pairProduct hC hu hJ] with x hx
  rw [equation_add (hu.isSmooth.isDiffAt x) (hJ.fst.isSmooth.isDiffAt x), add_assoc,
    add_sub_cancel_left]
  exact hx

end FurtherProofs.MonopoleKnot.SpincBundle
