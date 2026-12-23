/-
Quadratic equations of Dirac type on sections of class `L²_2`, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Polynomial
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Dirac
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Product

/-!
# Quadratic equations on sections of class `L²_2` over orbifolds

The equations of gauge theory with gauge fixing are, in terms of the difference `w` to a given
field `a`, of the form `∑ i, γ i (∇ i w) + B a w + B w w / 2` with a parallel symbol `γ` and a
parallel pairing `B`.  On sections of class `L²_2` this is a smooth map with values in the sections
of class `L²_1`.

## Main definition

* `FurtherProofs.Orbifold.IsParallelSymbol.secondPolynomial`: the map.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.contDiff_secondPolynomial`: the map is smooth.
* `FurtherProofs.Orbifold.IsParallelSymbol.coeFn_jetValue_secondPolynomial`: its values.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.IsParallelSymbol

open InstantonKnot.IsParallelSymbol (coeFn_map_add_add contDiff_add_half_smul)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {B : V →ₗ[ℝ] V →ₗ[ℝ] W}
  {C : ℝ≥0} {a w : M → V} (h : IsParallelSymbol F F' γ) (hB : IsParallelPairing F F F' B)
  (hC : T.IsSobolevPiece univ C) (ha : F.IsBounded a)

/-- **The quadratic equation** on sections of class `L²_2`. -/
def secondPolynomial (J : F.secondJets) : F'.jets :=
  h.secondOperator J + MetricBundle.pairJets hB ha (F.toJet J) +
    (1 / 2 : ℝ) • MetricBundle.secondProduct hC hB J J

theorem contDiff_secondPolynomial : ContDiff ℝ ∞ (h.secondPolynomial hB hC ha) :=
  contDiff_add_half_smul _ _ _ _

/-- **The values of the polynomial** at smooth sections. -/
theorem coeFn_jetValue_secondPolynomial {J : F.secondJets} (hJ : F.IsSecondJet J.1 w) :
    F'.jetValue (h.secondPolynomial hB hC ha J) =ᵐ[T.volume] fun x =>
      ∑ i, γ i (F.deriv i w x) + B (a x) (w x) + (1 / 2 : ℝ) • B (w x) (w x) := by
  refine (coeFn_map_add_add F'.jetValue _ _ _).trans ?_
  have hD : F'.jetValue (h.secondOperator J) =ᵐ[T.volume] fun x => ∑ i, γ i (F.deriv i w x) := by
    rw [h.jetValue_secondOperator]
    exact MetricBundle.IsJet.coeFn_diracOperator (J := F.toJet J) hJ.fst γ
  filter_upwards [hD, MetricBundle.coeFn_jetValue_pairJets hB ha (F.toJet J),
    MetricBundle.coeFn_jetValue_secondProduct hC hB J J, hJ.fst.fst_ae_eq] with x h1 h2 h3 h4
  have h5 : F.jetValue (F.toJet J) x = w x := h4
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 (h2.trans (congrArg _ h5)))
    (congrArg _ (h3.trans (by rw [h5])))

end FurtherProofs.Orbifold.IsParallelSymbol
