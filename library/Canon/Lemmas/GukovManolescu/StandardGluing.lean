/-
The standard gluing of plumbing graphs, and attached chains.
-/
import Canon.Lemmas.GukovManolescu.AttachChain

/-!
# Standard gluing of plumbing graphs

Two plumbed knot complements are glued along their boundaries by gluing their plumbing graphs at the
distinguished vertices: these are identified and their weights added.  A chain attached to a graph
at a vertex is such a gluing of the graph, completed by a distinguished leaf, with the linear graph
of the chain.

## Main definitions

* `Plumbing.Graph.IsStandardGluing`: the gluing of two plumbing graphs at a vertex of each.

## Main results

* `Plumbing.Graph.isStandardGluing_attachChain`: attached chains are standard gluings.
-/

namespace Plumbing.Graph

/-- The plumbing graph `Δ` is the **standard gluing** of `Γ₁` and `Γ₂` at their vertices `v₁` and
`v₂`: the union of the two graphs with these vertices identified and their weights added up.

See more: gukov-manolescu-two-variable-series p.29 -/
def IsStandardGluing {r s t : ℕ} (Γ₁ : Graph r) (v₁ : Fin r) (Γ₂ : Graph s) (v₂ : Fin s)
    (Δ : Graph t) : Prop :=
  ∃ (f₁ : Fin r ↪ Fin t) (f₂ : Fin s ↪ Fin t),
    (∀ i j, f₁ i = f₂ j ↔ i = v₁ ∧ j = v₂) ∧ (∀ x, (∃ i, f₁ i = x) ∨ ∃ j, f₂ j = x) ∧
      Δ.graph = Γ₁.graph.map f₁ ⊔ Γ₂.graph.map f₂ ∧
      (∀ i ≠ v₁, Δ.weight (f₁ i) = Γ₁.weight i) ∧ (∀ j ≠ v₂, Δ.weight (f₂ j) = Γ₂.weight j) ∧
      Δ.weight (f₁ v₁) = Γ₁.weight v₁ + Γ₂.weight v₂

variable {s n : ℕ} (Γ : Graph s) (v : Fin s)

/-- **An attached chain is a standard gluing.**  The graph `Γ` with a distinguished leaf of weight
`m` at `v`, glued to the linear graph with the weights `k` at its first vertex, is `Γ` with a chain
attached at `v`, to the first weight of which `m` is added. -/
theorem isStandardGluing_attachChain (m : ℤ) (k : Fin (n + 1) → ℤ) :
    IsStandardGluing (Γ.attachChain v ![m]) (Fin.last s) ⟨SimpleGraph.pathGraph (n + 1), k⟩ 0
      (Γ.attachChain v (Function.update k 0 (m + k 0))) := by
  have hc : s + (0 + 1) ≤ s + (n + 1) := by omega
  have hl : Fin.last s = Fin.natAdd s (0 : Fin (0 + 1)) := rfl
  have hleft (i : Fin (s + (0 + 1))) (j : Fin s) :
      Fin.castLE hc i = Fin.castAdd (n + 1) j ↔ i = Fin.castAdd (0 + 1) j := by
    simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_castAdd]
  have hright (i : Fin (s + (0 + 1))) (j : Fin (n + 1)) :
      Fin.castLE hc i = Fin.natAdd s j ↔ i = Fin.natAdd s 0 ∧ j = 0 := by
    simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_natAdd, Fin.val_zero]
    omega
  have hne (i : Fin s) (j : Fin (n + 1)) : Fin.natAdd s j ≠ Fin.castAdd (n + 1) i :=
    fun h => castAdd_ne_natAdd i j h.symm
  refine ⟨Fin.castLEEmb hc, Fin.natAddEmb s, fun i j => hright i j, fun x => ?_, ?_, fun i hi => ?_,
    fun j hj => ?_, ?_⟩
  · cases x using Fin.addCases with
    | left i => exact Or.inl ⟨Fin.castAdd (0 + 1) i, rfl⟩
    | right j => exact Or.inr ⟨j, rfl⟩
  · ext a b
    rw [SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.map_adj]
    simp only [Fin.castLEEmb_apply, Fin.natAddEmb_apply]
    cases a using Fin.addCases with
    | left a =>
      cases b using Fin.addCases with
      | left b => simp [hleft, hne, adj_attachChain_castAdd_castAdd]
      | right b => simp [hleft, hright, hne, adj_attachChain_castAdd_natAdd]
    | right a =>
      cases b using Fin.addCases with
      | left b =>
        simp [SimpleGraph.adj_comm _ (Fin.natAdd s _), hleft, hright, hne,
          adj_attachChain_castAdd_natAdd]
      | right b => simp [hright, adj_attachChain_natAdd_natAdd, SimpleGraph.pathGraph_adj]
  · cases i using Fin.addCases with
    | left i => exact (Fin.append_left Γ.weight _ i).trans (Fin.append_left Γ.weight _ i).symm
    | right i => exact absurd (by rw [hl, Fin.fin_one_eq_zero i]) hi
  · simp [attachChain, hj]
  · rw [hl, show Fin.castLEEmb hc (Fin.natAdd s (0 : Fin (0 + 1))) = Fin.natAdd s 0 from rfl]
    simp [attachChain]

end Plumbing.Graph
