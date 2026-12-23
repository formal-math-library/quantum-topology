/-
Connected Jacobi diagrams and connected graphs.
-/
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected diagrams are connected graphs

## Main result

* `Jacobi.Diagram.connected_iff_fromRel`: a diagram is connected exactly when its vertices and legs
  with its edges are a connected graph in the sense of Mathlib.
-/

namespace Jacobi.Diagram

variable {V L : Type*}

/-- **A diagram is connected exactly when its graph is**: the simple graph on its vertices and legs
in which two different ones are adjacent when an edge joins them. -/
theorem connected_iff_fromRel (D : Diagram V L) :
    D.Connected ↔ (SimpleGraph.fromRel D.Adj).Connected := by
  rw [SimpleGraph.connected_iff, and_comm, Connected]
  refine and_congr_right fun _ => forall₂_congr fun a b => ?_
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨Relation.ReflTransGen.lift' id (fun a b h => ?_) a b,
    Relation.ReflTransGen.lift id (fun a b h => ?_) a b⟩
  · by_cases hab : a = b
    · exact hab ▸ .refl
    · exact .single ⟨hab, Or.inl h⟩
  · exact h.2.elim id Adj.symm

end Jacobi.Diagram
