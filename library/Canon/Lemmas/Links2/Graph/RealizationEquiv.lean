/-
Isomorphic graphs have homeomorphic realizations.
-/
import Canon.Lemmas.Links2.Graph.Realization

/-!
# The realizations of isomorphic graphs

## Main results

* `Published2.Graph.Realization.mapEdges`: the continuous map of a morphism of graphs that sends
  edges to edges.
* `Published2.Graph.Realization.homeomorphOfEquiv`: isomorphic graphs have homeomorphic
  realizations.
-/

namespace Published2.Graph.Realization

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- The continuous map of a morphism of graphs that sends edges to edges. -/
def mapEdges (ν : V → W) (δ : L → K) (hr : ∀ e, δ (Γ.reverse e) = Δ.reverse (δ e))
    (ht : ∀ e, ν (Γ.target e) = Δ.target (δ e)) : C(Realization Γ, Realization Δ) :=
  lift (fun v => vertex Δ (ν v)) (fun e => edgePoint Δ (δ e))
    (fun e => by rw [edgePoint_zero, LinkGraph.source, LinkGraph.source, ht, hr])
    (fun e t => by rw [hr, edgePoint_reverse]) fun e => continuous_edgePoint (δ e)

/-- The homeomorphism between the realizations of isomorphic graphs. -/
def homeomorphOfEquiv (ν : V ≃ W) (δ : L ≃ K) (hr : ∀ e, δ (Γ.reverse e) = Δ.reverse (δ e))
    (ht : ∀ e, ν (Γ.target e) = Δ.target (δ e)) : Realization Γ ≃ₜ Realization Δ where
  toFun := mapEdges ν δ hr ht
  invFun := mapEdges ν.symm δ.symm (fun e => by rw [Equiv.symm_apply_eq, hr, δ.apply_symm_apply])
    fun e => by rw [Equiv.symm_apply_eq, ht, δ.apply_symm_apply]
  left_inv x := by rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩ <;> simp [mapEdges]
  right_inv x := by rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩ <;> simp [mapEdges]
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

end Published2.Graph.Realization
