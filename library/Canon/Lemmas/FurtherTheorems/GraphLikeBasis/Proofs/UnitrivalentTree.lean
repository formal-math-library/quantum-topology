/-
Uni-trivalent graphs of genus zero.
-/
import Canon.Lemmas.Checks.Proofs.BandedGraphBetti
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.GraphLikeTree

/-!
# Uni-trivalent graphs of genus zero

A graph onto which a disc retracts has one vertex more than edges.  So with at most one edge it is a
single vertex or an arc.

## Main results

* `FurtherTheorems.GraphLikeBasis.isGraphLikeTree_iff`: the graphs of the graph-like basis.
-/

open Checks.BandedGraph WRT

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)

/-- The graphs of the graph-like basis are the lollipop trees and the uni-trivalent graphs of genus
zero. -/
theorem isGraphLikeTree_iff :
    IsGraphLikeTree G loop ↔ IsLollipopTree G loop ∨ g = 0 ∧ IsUnitrivalentGraph G g := by
  refine or_congr_right (and_congr_right ?_)
  rintro rfl
  refine and_congr_right fun hF => and_congr_right fun hG => ⟨Or.imp_left fun h => by omega, ?_⟩
  have h := card_edges_add_one hF hG
  refine fun h1 => h1.elim (fun h1 => ?_) Or.inr
  obtain rfl | rfl : nE = 0 ∨ nE = 1 := by omega
  · exact Or.inl ⟨by omega, rfl⟩
  obtain rfl : nV = 2 := by omega
  refine Or.inr fun v => Or.inr ?_
  have hne : G.ends 0 false ≠ G.ends 0 true := fun h2 => by
    have h3 := forall_iff_of_edges hF hG (p := fun v => v = G.ends 0 false) fun e => by
      rw [Subsingleton.elim e 0, h2]
    have h4 := (h3 (G.ends 0 false) 0).1 rfl
    have h5 := (h3 (G.ends 0 false) 1).1 rfl
    exact zero_ne_one (h4.trans h5.symm)
  have hv : v = G.ends 0 false ∨ v = G.ends 0 true := by
    omega
  refine Finset.card_eq_one.2 (hv.elim (fun hv => ⟨(0, false), ?_⟩) fun hv => ⟨(0, true), ?_⟩)
  all_goals
    subst hv
    ext ⟨e, b⟩
    obtain rfl := Subsingleton.elim e 0
    cases b <;> simp [Skein.StripGraph.halfEdges, hne, hne.symm]

end FurtherTheorems.GraphLikeBasis
