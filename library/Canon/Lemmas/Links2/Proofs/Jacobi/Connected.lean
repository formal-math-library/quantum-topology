import Canon.Jacobi.Operations
import Canon.Lemmas.Links2.Proofs.Jacobi.Matching

/-!
# Connected Jacobi diagrams

A numbered Jacobi diagram is connected if the graph left after removing the skeleton is. That graph
is an official uni-trivalent graph, whose legs are the points on the skeleton and the free legs, so
the notion is the official one for this graph.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type}

/-- A path joins two ends exactly if a chain of edges joins their vertices. -/
theorem reach_iff_linked (D : JacobiDiagram X C) (a b : D.Ends) :
    D.Reach a b ↔ (graph D).Linked (Diagram.vertexOf a) (Diagram.vertexOf b) := by
  have hv : ∀ a b : D.Ends, Diagram.vertexOf a = Diagram.vertexOf b → D.Reach a b := by
    rintro (⟨v, i⟩ | l) (⟨w, j⟩ | l') h <;> cases h
    · exact reach_vertexEnd _ _ _
    · exact .refl
  constructor
  · refine Relation.ReflTransGen.lift' Diagram.vertexOf (fun a b h => ?_) _ _
    rcases h with rfl | ⟨w, i, j, rfl, rfl⟩
    · exact .single ⟨a, rfl, rfl⟩
    · exact .refl
  · generalize hu : Diagram.vertexOf a = u
    intro h
    induction h using Relation.ReflTransGen.head_induction_on generalizing a with
    | refl => exact hv a b hu
    | head h _ ih =>
      obtain ⟨c, rfl, rfl⟩ := h
      exact (hv a c hu).trans ((reach_mate c).trans (ih _ rfl))

/-- **Connected Jacobi diagrams agree**: a numbered Jacobi diagram is connected exactly if the
official graph that is left after removing its skeleton is connected. -/
theorem isConnected_iff_connected_graph (D : JacobiDiagram X C) :
    D.IsConnected ↔ (graph D).Connected := by
  have hs : Function.Surjective (Diagram.vertexOf : D.Ends → _) := by
    rintro (v | l)
    exacts [⟨.inl (v, 0), rfl⟩, ⟨.inr l, rfl⟩]
  refine and_congr ⟨fun ⟨a⟩ => ⟨Diagram.vertexOf a⟩, fun ⟨a⟩ => ⟨(hs a).choose⟩⟩ ?_
  simp only [reach_iff_linked, hs.forall]

end Published2.Links.Jacobi
