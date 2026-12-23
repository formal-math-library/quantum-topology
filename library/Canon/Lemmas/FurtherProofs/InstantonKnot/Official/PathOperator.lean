/-
The operators of paths of connections on weighted paths of smooth pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator

/-!
# The operators of paths of connections

The operator of a path of connections on an admissible bundle is, on the paths of smooth pairs, the
derivative in time and the extended Hessians, moved to their complex linear parts by a switch.

## Main result

* `FurtherProofs.InstantonKnot.Official.isPathOperator_pathOperator`: the operator on paths.
-/

open scoped ContDiff
open Set InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (UnitField pathOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B : FrameOneForm A} (hB : P.IsConnection B) [MeasurableSpace M] [BorelSpace M] {w : Set M}
  (π : Perturbation A univ w) {L : SpinLift P (univ \ (∅ ∪ w))}
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
  {T : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}

include hS in
/-- **The operator along a path of connections** on paths of smooth pairs. -/
theorem isPathOperator_pathOperator {C : ℝ → FrameOneForm A} (hC : ∀ t, P.IsConnection (C t))
    {Q : ℝ → Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
    (hQ : ∀ t v x, ((Q t - T) v x).1 = ((quaternionBundle (I := I) g ho hA hB).hessian
      (isSmooth_toForm g ho hA hB (isOneForm_sub (hC t) hB)) v x).1 + WithLp.toLp 2
        (0, S.deriv (toForm (I := I) g ho hA (C t - B)) (fun y => (v y).1.snd) x))
    {ι : Type*} [Fintype ι] {bas : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))} {a b}
    (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac bas T a b)
    (s : ℝ → ℝ) :
    IsPathOperator T (fun t => switchedTerm T (Q t) (fieldEnd ho hA ξ hB) (s t))
      (sectionPath g ho hA hB) (pathOperator ξ π L C s) := fun _ _ hs => funext fun t =>
  pathOperator_apply_eq ho hA ξ hB π hS h (hC t) (hQ t) rfl hs

end FurtherProofs.InstantonKnot.Official
