import Canon.Other.Proofs.Lemmas.Manifold.Flow.Clock
import Canon.Published2.Flow.Flowout

/-!
# Flowouts of sections of flows

The flow of a vector field on a manifold is a continuous action of the real numbers. A function that
grows at unit speed along the orbits in an open invariant set is a clock for the flow, and its zero
set is a section. Flowing this section for all times is its flowout.

## Main definitions

* `Published2.Links.Flow.toFlow`: the flow of a vector field as a continuous action.

## Main statements

* `Published2.Links.Flow.flowOut_eq`: the map that flows the section of a clock for all times is the
  flowout of the section.
-/

namespace Published2.Links.Flow

open scoped Manifold ContDiff

/-- The flow of a vector field, defined for all times, as a continuous action of the real
numbers. -/
def toFlow {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)}
    (h : Canon.IsFlowOf φ X) : _root_.Flow ℝ M where
  toFun := φ
  cont' := h.contMDiff.continuous
  map_add' := h.map_add
  map_zero' := h.map_zero

/-- The map that carries a point `y` of the section of a clock and a time `t` to the place of `y`
after the time `t` is the flowout of the section, as a set of points of the manifold. -/
theorem flowOut_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin (n + 1))} (c : Canon.FlowClock φ X) :
    c.flowOut = Flow.flowout (toFlow c.isFlow) {x | x ∈ c.domain ∧ c.time x = 0} :=
  rfl

end Published2.Links.Flow
