/-
The numbers of ends and nodes of claspers: those of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Links2.Proofs.GraphClasper.Constituent
import Canon.Published2.Clasper.IncidentEnds
import Canon.Published2.GraphClasper.InternalDegree

/-!
# Ends of constituents and nodes of graph claspers

The proofs and the official files each count the ends of edges at a constituent of a clasper, and
the nodes of a graph clasper.  The numbers are the same for corresponding constituents and claspers.

## Main results

* `Published2.Links.GraphClasper.numIncidentEnds_kindEquiv`: the ends of a constituent.
* `Published2.Links.GraphClasper.internalDegree_eq`,
  `Published2.Links.GraphClasper.internalDegree_clasper`: the nodes of a graph clasper, for the
  translations of official claspers to the proofs and back.
-/

open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

open Published2.Clasper (numIncidentEnds)
open Published2.GraphClasper (internalDegree)

/-- **The numbers of ends agree**: a constituent of a graph clasper has as many ends in the proofs
as the official constituent of the same kind. -/
theorem numIncidentEnds_kindEquiv (k : Canon.Clasper.Constituent) :
    numIncidentEnds (kindEquiv k).1 = k.numEnds :=
  ends_kindEquiv k

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **The numbers of nodes agree**: the internal degree of an official graph clasper is the number
of nodes of the clasper of the proofs that any of its atlases gives. -/
theorem internalDegree_eq {G : Clasper.GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    internalDegree G = (h.toOtherClasper Clasper.ModelBridge.forthModel).numNodes :=
  (h.numNodes_toOtherClasper _).symm

/-- Every graph clasper `P` of the proofs has as many nodes as the official clasper of its star
charts, whose constituents are those of `P` in another order, given by `f`. -/
theorem internalDegree_clasper (P : Canon.GraphClasper o.toOther) {nl nd nn : ℕ}
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
    (hf : ∀ c, P.kind (f c) = Clasper.kindOf c) :
    internalDegree (Clasper.ModelBridge.backModel.clasper P f hf) = P.numNodes := by
  refine (Nat.card_fin nn).symm.trans (Nat.card_congr
    ((Equiv.ofBijective (fun u : Fin nn => (⟨.inr (.inr u), rfl⟩ :
      {c : Fin nl ⊕ Fin nd ⊕ Fin nn // Clasper.kindOf c = .node})) ⟨fun a b e => ?_,
        fun c => ?_⟩).trans (f.subtypeEquiv fun c => by rw [hf])))
  · simpa using congrArg Subtype.val e
  · rcases c with ⟨l | d | u, hc⟩
    exacts [Canon.Clasper.Constituent.noConfusion hc, Canon.Clasper.Constituent.noConfusion hc,
      ⟨u, rfl⟩]

end Published2.Links.GraphClasper
