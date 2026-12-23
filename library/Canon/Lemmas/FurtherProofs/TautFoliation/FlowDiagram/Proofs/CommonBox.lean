/-
Crossing boxes on the common orbits of two flows.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingBox

/-!
# Crossing boxes of two flows

A crossing box of a flow, restricted to an open set of orbits which are also orbits of another flow
with the same zeros, is a crossing box of the other flow.

## Main results

* `FurtherProofs.TautFoliation.IsCrossingBox.restr`
-/

noncomputable section

open Set Filter Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M}

/-- On a common orbit the fields of two flows are equal. -/
theorem field_eq_of_flow_eq {x : M.carrier} (h : ∀ t, H'.flow t x = H.flow t x) :
    H'.field x = H.field x := by
  have h1 := H.isFlow.isIntegralCurve x 0
  have h2 := H'.isFlow.isIntegralCurve x 0
  rw [show (fun t => H'.flow t x) = fun t => H.flow t x from funext h] at h2
  have h3 : (1 : ℝ) • H'.field (H.flow 0 x) = (1 : ℝ) • H.field (H.flow 0 x) :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) (hasMFDerivAt_unique h2 h1)
  rwa [one_smul, one_smul, H.isFlow.map_zero] at h3

/-- A crossing box, restricted to common orbits of two flows, is one of the other flow. -/
theorem IsCrossingBox.restr {q q' p : M.carrier}
    {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (he : IsCrossingBox H q q' p e) (hz : H'.zeros = H.zeros) {O : Set M.carrier} (hO : IsOpen O)
    (hp : p ∈ O) (h : ∀ x ∈ O, ∀ t, H'.flow t x = H.flow t x) :
    IsCrossingBox H' q q' p (e.restr O) := by
  have hs : (e.restr O).source = e.source ∩ O := e.restr_source' O hO
  refine ⟨restr_mem_maximalAtlas _ he.mem_maximalAtlas hO, hs ▸ ⟨he.mem_source, hp⟩, he.map_eq,
    he.positive, fun x hx => ?_, fun x hx k hk => ?_, fun x hx k hk => ?_⟩ <;> rw [hs] at hx
  · rw [field_eq_of_flow_eq (h x hx.2)]
    exact he.vertical x hx.1
  · simp only [h x hx.2]
    exact he.comesFrom_iff x hx.1 k (hz ▸ hk)
  · simp only [h x hx.2]
    exact he.goesTo_iff x hx.1 k (hz ▸ hk)

end FurtherProofs.TautFoliation

end
