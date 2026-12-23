/-
Fields near which families of monopole equations are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Global
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Limits

/-!
# Centres of slices

On pairs of class `L²_2` the equations of a family are smooth near a field which is bounded with all
derivatives and which tends to a field that is constant far out on the necks where the family is
perturbed.  Monopoles with limits at the ends are such fields, after a gauge transformation.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.IsConstantFarOut`: fields which are constant
  far out on a neck.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre`: the fields near which the equations
  are smooth.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasEnds`: far out the necks are those of the
  ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem`: the perturbations of the slices
  act on disjoint necks.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}

/-- Far out on the neck the weight of the perturbation and the slices of the field `v` do not
change. -/
def NeckTerm.IsConstantFarOut (N : S.NeckTerm) (v : M → PairSpace) : Prop :=
  ∃ R, ∀ s ∈ N.times, ∀ t ∈ N.times, (R < s ∧ R < t ∨ s < -R ∧ t < -R) →
    N.weight s = N.weight t ∧ N.slice v s = N.slice v t

namespace Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)

/-- The field `u` is bounded with all derivatives and, up to a pair of class `L²_2`, constant far
out on the necks of the perturbations. -/
structure IsCentre [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (u : M → PairSpace) : Prop where
  isSmooth : S.pairs.IsSmooth u
  exists_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ x, S.pairs.orderSize m u x ≤ C
  exists_isConstantFarOut : ∃ v, S.pairs.IsSmooth v ∧ (∀ m, (P.neckTerm m).IsConstantFarOut v) ∧
    ∃ J : S.pairs.secondJets, S.pairs.IsSecondJet J.1 fun x => u x - v x

/-- Far out on the ends `e` the perturbations are those of the slices, and fields which are constant
there are constant far out on the necks of the perturbations. -/
structure HasEnds (e : κ → S.End) : Prop where
  isAdapted : P.IsAdapted e
  isConstantFarOut {v : M → PairSpace} {a : ∀ k, (e k).datum.CriticalClass} {R : ℝ} :
    (∀ k, (e k).IsConstantAfter v (a k) R) → ∀ m, (P.neckTerm m).IsConstantFarOut v

/-- For the parameter `l` the perturbations of the slices act outside the open set `Ω`, on the
disjoint products `N k` with the times `t k`, where the metric is that of the necks. -/
structure IsNeckSystem (l : Λ) (Ω : Set M) (t : κ → M → ℝ) (N : κ → Set M) (J : κ → Set ℝ) :
    Prop where
  isProductSystem : T.IsProductSystem Ω t N J
  metric_eq_one (k : κ) {x : M} : x ∈ N k → (P.metric l).toFun x = 1
  coefficient_eq_zero_or (m : P.Index) : P.coefficient m l = 0 ∨
    Disjoint Ω (P.neckTerm m).support ∧ ∃ k, (P.neckTerm m).support ⊆ N k ∧
      N k ⊆ (P.neckTerm m).map.target ∧ ∀ x ∈ N k, ((P.neckTerm m).map.symm x).1 = t k x

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
