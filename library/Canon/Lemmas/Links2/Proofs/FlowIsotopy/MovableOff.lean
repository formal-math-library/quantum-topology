import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff
import Canon.Lemmas.Links2.Proofs.FlowIsotopy.Movable

/-!
# Subsets moved by flows off a set

The proofs on Morse functions move a subset of a manifold by flows of vector fields that vanish near
a given set, through `HandleCalculus.IsFlowMovableOff`. This is the official notion
`Published2.FlowIsotopy.IsFlowMovable`.

## Main result

* `Published2.Links.FlowIsotopy.isFlowMovableOff_iff`: the two notions agree.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.FlowIsotopy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **The two notions of a subset moved onto another one by flows off a set agree**, for all subsets
of every Hausdorff manifold. -/
theorem isFlowMovableOff_iff {K U V : Set M} :
    FlowIsotopy.IsFlowMovable (𝓡 n) K U V ↔ HandleCalculus.IsFlowMovableOff n K U V := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | flow _ X φ hX h0 hφ hK ih =>
      exact ih.tail
        ⟨φ, X, hX, (isFlowOf_iff hX).2 ⟨h0, hφ⟩, eventually_nhdsSet_iff_forall.1 hK, rfl⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨φ, X, hX, hφ, hK, rfl⟩ := h
      exact ih.flow X φ hX hφ.map_zero hφ.isIntegralCurve (eventually_nhdsSet_iff_forall.2 hK)

end Published2.Links.FlowIsotopy
