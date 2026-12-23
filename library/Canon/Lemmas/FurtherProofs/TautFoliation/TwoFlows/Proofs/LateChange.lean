/-
A flow changed above a surface between its graphs.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Collar
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingBox

/-!
# Late changes of a flow

A flow with a collar is changed between its graphs, above the surface of the collar and not over a
given part of it, so that the discs of the saddles become transverse.

## Main definitions

* `FurtherProofs.TautFoliation.IsLateChange`: such a change.
-/

noncomputable section

open Set Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The flow `H'` with the collar `C'` has transverse discs.  It is equal to the flow `H` with the
collar `C` below the surface, near the lines over `P` and off a compact set between the graphs. -/
structure IsLateChange (H : LinearZeroFlow M) (C : X × ℝ → M.carrier) (H' : LinearZeroFlow M)
    (C' : X × ℝ → M.carrier) (P : Set X) : Prop where
  zeros_eq : H'.zeros = H.zeros
  hasBranchesToExtrema : H'.HasBranchesToExtrema
  hasCrossingBoxes : HasCrossingBoxes H'
  isFlowCollar : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' C'
  eq_below : ∀ z, ∀ t ≤ 0, C' (z, t) = C (z, t)
  eventually_eq : ∀ᶠ z in 𝓝ˢ P, ∀ t, C' (z, t) = C (z, t)
  eqOn : ∃ L, IsCompact L ∧ L ⊆ range C ∧ EqOn H'.field H.field Lᶜ

end FurtherProofs.TautFoliation

end
