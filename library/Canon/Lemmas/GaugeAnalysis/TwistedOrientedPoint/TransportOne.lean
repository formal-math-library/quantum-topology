/-
The identity of the frames carries every border to itself.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex

/-!
# Transport of borders along the identity

## Main results

* `GaugeAnalysis.TwistedOrientation.transport_conjugateBy_one`: the identity of the frames carries every
  border to itself.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb FarTopology.Excision
open SingularInstanton (Border)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}
  {Q : BifoldBundle A}

/-- The identity of the frames carries every border to itself. -/
theorem transport_conjugateBy_one (b : Border (PairPaths A) (PairPaths A)) :
    b.transport (conjugateBy fun _ _ => 1) (conjugateBy fun _ _ => star (1 : End3)) = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  have e : ∀ u : PairPaths A, conjugateBy (fun _ _ => (1 : End3)) u = u := fun u => by
    refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [conjugateBy, star_one]
  show (⟨m, n, fun j => conjugateBy _ (ψ j), fun u => Q (conjugateBy _ u), M⟩ : Border _ _) = _
  simp only [star_one, e]

end GaugeAnalysis.TwistedOrientation

end
