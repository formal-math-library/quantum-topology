/-
The boundary cycles of a fat graph and the faces of the official fat graph.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.RibbonGraph
import Canon.Lemmas.Links2.Proofs.Surface.FatGraph
import Canon.Lemmas.Surface.FatGraph.Efficient.Monogon
import Canon.Published2.FatGraph.Face

/-!
# Darts on one boundary cycle

In the proofs on mapping classes two darts of a fat graph lie on one boundary cycle when steps along
the boundary lead from one to the other. This says that the boundary of one face of the official fat
graph runs along both darts.

## Main results

* `Published2.Links.FatGraph.sameFace_iff`
-/

namespace Published2.Links.FatGraph

open SurfaceFatGraph (toFatGraph)

variable (G : Surface.FatGraph)

/-- **Boundary cycles are faces**, for all darts of every fat graph: two darts lie on one boundary
cycle in the sense of the proofs exactly when the boundary of one face of the official fat graph
runs along both of them. The official fat graph names a link after the dart at its end, so the links
that run along the two darts are the reverses of those named after them. -/
theorem sameFace_iff (d e : G.Dart) : G.SameFace d e ↔
    Published2.FatGraph.faceOf (toFatGraph G) ((toFatGraph G).reverse d) =
      Published2.FatGraph.faceOf (toFatGraph G) ((toFatGraph G).reverse e) := by
  have hs : Function.Semiconj G.τ G.next (toFatGraph G).facePerm := fun _ => rfl
  have := G.finite_dart
  refine Iff.trans ?_ (Sum.inl_injective.eq_iff.trans (Quotient.eq (r :=
    Equiv.Perm.SameCycle.setoid (toFatGraph G).facePerm))).symm
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact (hs.iterate_right n d).symm
  · intro h
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    refine ⟨n, (Function.Involutive.injective G.τ_τ) ?_⟩
    rw [hs.iterate_right n d, Equiv.Perm.iterate_eq_pow]
    exact hn

end Published2.Links.FatGraph
