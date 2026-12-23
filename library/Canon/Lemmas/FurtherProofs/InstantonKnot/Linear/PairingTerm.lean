/-
Products with bounded sections and operators of first order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# Products and operators of first order

Let a parallel pairing act on the sections and on the values of an operator of first order, and let
it commute with the symbol.  Then the product with a bounded section commutes with the operator, up
to a term of order zero with the covariant derivative of the section.

## Main definition

* `FurtherProofs.InstantonKnot.symbolPairing γ B`: the term of order zero.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.diracOperator_pairJets`: the operator at a product.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The symbol at a pairing with the values of a one-form. -/
def symbolPairing (γ : Fin n → V →L[ℝ] W) (B : U →ₗ[ℝ] V →ₗ[ℝ] V) :
    (PiLp 2 fun _ : Fin n => U) →ₗ[ℝ] V →ₗ[ℝ] W :=
  ∑ i, (B.compr₂ (γ i).toLinearMap) ∘ₗ PiLp.projₗ 2 (fun _ : Fin n => U) i

theorem symbolPairing_apply (γ : Fin n → V →L[ℝ] W) (B : U →ₗ[ℝ] V →ₗ[ℝ] V)
    (a : PiLp 2 fun _ : Fin n => U) (v : V) : symbolPairing γ B a v = ∑ i, γ i (B (a i) v) := by
  simp [symbolPairing]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M n} [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] {F₀ : MetricBundle T U} {F : MetricBundle T V} {B : U →ₗ[ℝ] V →ₗ[ℝ] V}
  {B' : U →ₗ[ℝ] W →ₗ[ℝ] W} {γ : Fin n → V →L[ℝ] W} {a : M → U}

/-- **The operator at a product with a bounded section.** -/
theorem MetricBundle.diracOperator_pairJets (hB : IsParallelPairing F₀ F F B)
    (hγ : ∀ i p v, γ i (B p v) = B' p (γ i v)) (ha : F₀.IsBounded a) (J : F.jets) :
    F.diracOperator γ 0 (pairJets hB ha J) =
      fieldMulL T.volume _ (ha.memLp B') (F.diracOperator γ 0 J) +
        fieldMulL T.volume _ (ha.memLp_gradient (symbolPairing γ B)) (F.jetValue J) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diracOperator_zero (γ := γ) (pairJets hB ha J), coeFn_pairJet_snd B ha J.1,
    Lp.coeFn_add (fieldMulL T.volume _ (ha.memLp B') (F.diracOperator γ 0 J))
      (fieldMulL T.volume _ (ha.memLp_gradient (symbolPairing γ B)) (F.jetValue J)),
    coeFn_fieldMulL (ha.memLp B') (F.diracOperator γ 0 J),
    coeFn_fieldMulL (ha.memLp_gradient (symbolPairing γ B)) (F.jetValue J),
    coeFn_diracOperator_zero (γ := γ) J] with x h1 h2 h3 h4 h5 h6
  have h7 (i : Fin n) : F.jetGradient (pairJets hB ha J) x i =
      B (a x) (F.jetGradient J x i) + B (F₀.gradient a x i) (F.jetValue J x) :=
    congrArg (fun b : PiLp 2 fun _ : Fin n => V => b i) h2
  have h8 : B'.toContinuousBilinearMap (a x) (∑ i, γ i (F.jetGradient J x i)) =
      ∑ i, γ i (B (a x) (F.jetGradient J x i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hγ i _ _).symm
  have h9 : (symbolPairing γ B).toContinuousBilinearMap (F₀.gradient a x) (F.jetValue J x) =
      ∑ i, γ i (B (F₀.gradient a x i) (F.jetValue J x)) := symbolPairing_apply γ B _ _
  rw [h1, h3, Pi.add_apply, h4, h5, h6, h8, h9, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h7, map_add]

end FurtherProofs.InstantonKnot
