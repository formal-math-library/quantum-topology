/-
Links formed by edges of a triangulation.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.FiniteTriangulation
import Canon.Published2.Triangulation.LinkEdges
import Canon.QuantumHyperbolic.StateSum.Proofs.LinkedWeights

/-!
# Links formed by edges of a triangulation

The proofs say for the barycentric weights of a triangulated space that edges form a link
(`QuantumHyperbolic.IsLinkEdges`), the official library for its triangulation
(`Published2.Triangulation.RealizesLink`).  The two agree for every finite triangulation, and so for
all weights whose vertices are `0, …, n - 1`.  The proofs also allow other names for the vertices,
and infinitely many of them.

## Main statements

* `Published2.Links.QuantumHyperbolic.isLinkEdges_iff`: for the weights of a triangulation.
* `Published2.Links.QuantumHyperbolic.isLinkEdges_iff_toTriangulation`: for the triangulation of
  weights.
-/

namespace Published2.Links.QuantumHyperbolic

open Manifold3 _root_.QuantumHyperbolic BarycentricWeights

variable {X : Type*} [TopologicalSpace X]

/-- **Edges of a finite triangulation form a link** for its barycentric weights exactly when they
realise this link officially. -/
theorem isLinkEdges_iff (T : TriangulationB X) (H : Finset (Finset (Fin T.numVertices)))
    (L : Set X) : IsLinkEdges (ofTriangulation T) H L ↔ Triangulation.RealizesLink T H L := by
  have h : ⋃ e ∈ H, (ofTriangulation T).closedFace e = ⋃ e ∈ H, T.simplex e :=
    Set.iUnion₂_congr fun e _ => closedFace_ofTriangulation T e
  exact ⟨fun hH => ⟨fun e he => ⟨hH.mem_faces e he, hH.card_eq_two e he⟩,
      fun v => (hH.degree v).symm, h.symm.trans hH.iUnion_eq⟩,
    fun hH => ⟨fun e he => (hH.isEdge e he).1, fun e he => (hH.isEdge e he).2,
      fun v => (hH.card_vertex v).symm, h.trans hH.iUnion_eq⟩⟩

/-- **Edges of barycentric weights** with the vertices `0, …, n - 1` **form a link** exactly when
they realise this link in the triangulation with these weights. -/
theorem isLinkEdges_iff_toTriangulation {n : ℕ} (W : Weights X (Fin n)) (hW : ∀ v, {v} ∈ W.faces)
    (H : Finset (Finset (Fin n))) (L : Set X) :
    IsLinkEdges W H L ↔ Triangulation.RealizesLink (toTriangulation W hW) H L := by
  have h := isLinkEdges_iff (toTriangulation W hW) H L
  rwa [ofTriangulation_toTriangulation] at h

end Published2.Links.QuantumHyperbolic
