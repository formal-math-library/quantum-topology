import Canon.Knot.Tube

/-!
# Thinned tubes

A tube thinned radially is a tube with the same framing, and a tube in the 3-sphere that misses
the pole is the image of a tube in space.
-/

noncomputable section

open scoped Manifold ContDiff Topology

open Real Set Function Metric

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

variable {n : ℕ}

/-- Two tubes with the same parametrizations are equal. -/
@[ext] theorem ext {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {L : Link (𝓡 3) M n} {T T' : Tube L} (h : ∀ i p, T i p = T' i p) : T = T' := by
  cases T; cases T'
  congr
  funext i p
  exact h i p

end FurtherProofs.DInvariant.Knot.Tube

end
