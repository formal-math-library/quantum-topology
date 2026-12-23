import Canon.Lemmas.Links.Proofs.ToricCode.TorusLattice
import Canon.Lemmas.Links.ToricCode.LinkBoundary
import Canon.Lemmas.ToricCode.SpaceTime
import Canon.Published.ToricCode.SpacetimeLattice

/-!
# The links of the space-time lattice

The history of repeated syndrome measurements is recorded on a graph with a horizontal edge for
every qubit and a vertical edge for every check in each round. The maps `EdgeTrail.histSrc` and
`EdgeTrail.histTgt` give the two ends of its edges. They are the source and target maps of
`Published.ToricCode.spacetimeLattice`. For the square lattice on the torus the edges of the graph
are `TorusChain.History L T`.

## Main results

* `Published.Links.SpacetimeLattice.histSrc_comp`, `Published.Links.SpacetimeLattice.histTgt_comp`:
  the ends of the links.
* `Published.Links.SpacetimeLattice.ends_historyEquiv`: the same for the torus.
* `Published.Links.SpacetimeLattice.boundary_comp_equiv`,
  `Published.Links.SpacetimeLattice.boundary_comp_historyEquiv`: the boundary of a chain.
-/

open EdgeTrail Published.ToricCode TorusChain
open CombinatorialMapB hiding dual boundary

namespace Published.Links.SpacetimeLattice

section Quiver

variable (Q : SourceTargetQuiver) (T : ℕ)

/-- The map `EdgeTrail.histSrc` to the first ends of the links of the history graph is the source
map of `Published.ToricCode.spacetimeLattice`. -/
theorem histSrc_comp :
    histSrc Q.s ∘ Equiv.sumProdDistrib Q.I₁ Q.I₀ (Fin T) = (spacetimeLattice Q T).s := by
  ext1 ⟨l | x, k⟩ <;> rfl

/-- The map `EdgeTrail.histTgt` to the second ends of the links of the history graph is the target
map of `Published.ToricCode.spacetimeLattice`. -/
theorem histTgt_comp :
    histTgt Q.t ∘ Equiv.sumProdDistrib Q.I₁ Q.I₀ (Fin T) = (spacetimeLattice Q T).t := by
  ext1 ⟨l | x, k⟩ <;> rfl

variable {Q}

/-- The boundary of a chain of edges is the same in the two versions `EdgeTrail.boundary` and
`Published.ToricCode.linkBoundary`, for a graph whose edges are in bijection with the links of a
quiver and have the same ends. -/
theorem boundary_comp_equiv [Fintype Q.I₁] [DecidableEq Q.I₀] {ι : Type*} [Fintype ι]
    {s t : ι → Q.I₀} (e : ι ≃ Q.I₁) (hs : ∀ i, s i = Q.s (e i)) (ht : ∀ i, t i = Q.t (e i))
    (c : Q.I₁ → ZMod 2) : EdgeTrail.boundary s t (c ∘ e) = linkBoundary Q c := by
  funext v
  rw [linkBoundary_apply, ← e.sum_comp]
  simp only [EdgeTrail.boundary, Function.comp_apply, hs, ht]

end Quiver

section Torus

variable (L T : ℕ) [NeZero L]

/-- The edges of the history graph of the torus as the links of the space-time lattice of the square
lattice on the torus. -/
def historyEquiv : History L T ≃ (spacetimeLattice (torusLattice L) T).I₁ :=
  (((TorusLattice.edgeEquiv L).prodCongr (.refl (Fin T))).sumCongr (.refl _)).trans
    (Equiv.sumProdDistrib _ _ _).symm

variable {L T}

/-- **`TorusChain.History` agrees with `Published.ToricCode.spacetimeLattice`.** Every edge of the
history graph of the torus has the same two ends as the corresponding link of the space-time lattice
of `Published.ToricCode.torusLattice`. -/
theorem ends_historyEquiv (l : History L T) :
    histSrc src l = (spacetimeLattice (torusLattice L) T).s (historyEquiv L T l) ∧
      histTgt tgt l = (spacetimeLattice (torusLattice L) T).t (historyEquiv L T l) := by
  rcases l with ⟨⟨⟨x, y⟩, b⟩, k⟩ | ⟨v, k⟩
  · constructor <;> fin_cases b
    · rfl
    · rfl
    all_goals simp [histTgt, historyEquiv, TorusLattice.edgeEquiv, tgt, squareTorus, ofTables,
      squareTorusFlip, squareTorusFlipFun, Function.Involutive.toPerm]
  · exact ⟨rfl, rfl⟩

/-- A chain of links of the space-time lattice of the torus has the same boundary as a chain of
edges of the history graph. -/
theorem boundary_comp_historyEquiv (c : (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2) :
    EdgeTrail.boundary (histSrc src) (histTgt tgt) (c ∘ historyEquiv L T) =
      linkBoundary (spacetimeLattice (torusLattice L) T) c :=
  boundary_comp_equiv _ (fun l ↦ (ends_historyEquiv l).1) (fun l ↦ (ends_historyEquiv l).2) c

end Torus

end Published.Links.SpacetimeLattice
