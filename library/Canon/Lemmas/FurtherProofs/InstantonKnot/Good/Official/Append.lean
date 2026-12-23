/-
The gradient of two lists of cylinder functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Combination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Critical

/-!
# Two lists of cylinder functions

A perturbation is a list of cylinder functions with coefficients.  The gradient of two lists
together is the sum of their gradients, so sums of slice terms belong to two lists together.

## Main results

* `FurtherProofs.InstantonKnot.gradient_append`: the gradient.
* `FurtherProofs.InstantonKnot.Official.isTermOf_append`: the slice term.
-/

open scoped Manifold ContDiff
open Set Manifold InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} {U w : Set M}
  (g : BifoldMetric A) {P : BifoldBundle A} {L : SpinLift P (U \ (∅ ∪ w))} {B : FrameOneForm A}
  {π π' : InstantonWeb.Perturbation A U w}

/-- **The gradient of two lists** of cylinder functions is the sum of their gradients. -/
theorem gradient_append (hB : P.IsConnection B) :
    InstantonWeb.Perturbation.gradient (List.append π π') g L B =
      π.gradient g L B + π'.gradient g L B := by
  have h (π : InstantonWeb.Perturbation A U w) := gradient_eq_sum_push g (L := L) hB π
    (fun D => InstantonWeb.Perturbation.gradient [(1, D)] g L B) fun e _ => by
      have h := isGradient_gradient [(1, e.2)] g L hB
      refine ⟨h.1, fun i K hK hreg hinj b hb hb0 => ?_⟩
      simpa [InstantonWeb.Perturbation.eval] using h.2 i K hK hreg hinj b hb hb0
  rw [h π, h π']
  exact (h _).trans ((congrArg List.sum List.map_append).trans List.sum_append)

namespace Official

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- **The term of two lists** of cylinder functions is the sum of their terms. -/
theorem isTermOf_append (hB : P.IsConnection B)
    {S S' : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hS' : IsTermOf g ho hA π' L hB S') : IsTermOf g ho hA (List.append π π') L hB (S + S') :=
  fun B' hB' => by
    refine Eq.trans ?_ (congrArg (toForm (I := I) g ho hA) (gradient_append g hB')).symm
    rw [toForm_add, ← hS B' hB', ← hS' B' hB']
    rfl

end Official

end FurtherProofs.InstantonKnot
