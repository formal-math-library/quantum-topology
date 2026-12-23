/-
Quadratic equations of Dirac type on sections of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product

/-!
# Quadratic equations on sections of class `L²_2`

The equations of gauge theory with gauge fixing are, in terms of the difference `w` to a given
field `a`, of the form `∑ i, γ i (∇ i w) + B a w + B w w / 2` with a parallel symbol `γ` and a
parallel pairing `B`.  On sections of class `L²_2` this is a smooth map with values in the sections
of class `L²_1`.

## Main definition

* `FurtherProofs.InstantonKnot.IsParallelSymbol.secondPolynomial`: the map.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.contDiff_secondPolynomial`: the map is smooth.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.coeFn_jetValue_secondPolynomial`: its values.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsSobolevPiece)

noncomputable section

namespace FurtherProofs.InstantonKnot.IsParallelSymbol

/-- Quadratic polynomials are smooth. -/
theorem contDiff_add_half_smul {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (B : X' →L[ℝ] Y) (t : X →L[ℝ] X') (Q : X →L[ℝ] X →L[ℝ] Y) :
    ContDiff ℝ ∞ fun x => A x + B (t x) + (1 / 2 : ℝ) • Q x x := by
  fun_prop

/-- The values of a quadratic polynomial. -/
theorem coeFn_map_add_add {α X V : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : X →L[ℝ] Lp V 2 μ) (f g k : X) :
    L (f + g + (1 / 2 : ℝ) • k) =ᵐ[μ] fun x => L f x + L g x + (1 / 2 : ℝ) • L k x := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (L f + L g) ((1 / 2 : ℝ) • L k), Lp.coeFn_add (L f) (L g),
    Lp.coeFn_smul (1 / 2 : ℝ) (L k)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {B : V →ₗ[ℝ] V →ₗ[ℝ] W}
  {C : ℝ≥0} {a w : M → V} (h : IsParallelSymbol F F' γ) (hB : IsParallelPairing F F F' B)
  (hC : IsSobolevPiece I T.frame univ C) (ha : F.IsBounded a)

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

end FurtherProofs.InstantonKnot.IsParallelSymbol
