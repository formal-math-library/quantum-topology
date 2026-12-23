import Canon.Published2.Graph.Iso

/-!
# Inverse isomorphisms of graphs
-/

namespace Published2

variable {V L W K : Type*}

/-- The inverse of an isomorphism of graphs. -/
def Graph.Iso.symm {Γ : LinkGraph V L} {Δ : LinkGraph W K} (φ : Graph.Iso Γ Δ) : Graph.Iso Δ Γ where
  onVertex := φ.onVertex.symm
  onEdge := φ.onEdge.symm
  onEdge_reverse e := by rw [Equiv.symm_apply_eq, φ.onEdge_reverse, Equiv.apply_symm_apply]
  target_onEdge e := by rw [Equiv.eq_symm_apply, ← φ.target_onEdge, Equiv.apply_symm_apply]

/-- The inverse of an isomorphism of fat graphs. -/
def FatGraph.Iso.symm {Γ : FatGraph V L} {Δ : FatGraph W K} (φ : FatGraph.Iso Γ Δ) :
    FatGraph.Iso Δ Γ where
  __ := φ.toIso.symm
  onEdge_next e := φ.onEdge.symm_apply_eq.2 (by
    rw [φ.onEdge_next]
    exact congrArg Δ.next (φ.onEdge.apply_symm_apply e).symm)

end Published2
