/-
The cuts of a surface gluing as subsets of the surface.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.Edges

/-!
# The cuts of a surface gluing

The cuts, without their ends, are disjoint closed connected subsets of the surface without its
marked points.

## Main definitions and results

* `Published2.Links.SurfaceGluing.cut`: a cut without its ends.
* `Published2.Links.SurfaceGluing.compl_offCut`: the union of the cuts.
-/

noncomputable section

open Set Function Canon
open scoped Manifold

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- A cut without its ends. -/
def cut (d : Fin G.numCuts) : Set S.punctured := Subtype.val ⁻¹' (G.cutArc d).inner

theorem isClosed_cut (d : Fin G.numCuts) : IsClosed (cut G d) := G.isClosed_preimage_inner d

theorem disjoint_cut : Pairwise (Disjoint on cut G) := fun _ _ h => (G.cutArc_disjoint h).preimage _

theorem isPreconnected_cut (d : Fin G.numCuts) : IsPreconnected (cut G d) := by
  obtain ⟨γ, -, hγ, hr, -⟩ := exists_edges G d
  rw [cut, ← hr]
  exact isPreconnected_range hγ.continuous

theorem compl_offCut : G.offCutᶜ = ⋃ d, cut G d := by
  ext x
  simp [SurfaceGluing.offCut, cut]

end Published2.Links.SurfaceGluing
