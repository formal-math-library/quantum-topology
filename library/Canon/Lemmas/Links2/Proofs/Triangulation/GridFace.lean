/-
The faces of the integer grid: the notion of the proofs and the simplices of the Kuhn triangulation.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.GridFace
import Canon.Published3.Topology.KuhnTriangulation

/-!
# Faces of the integer grid

`Canon.IsGridFace coord s` says that the integer points `coord x`, for `x` in the finite set `s`,
are pairwise comparable and lie in a unit box.

## Main result

* `Published2.Links.Kuhn.isGridFace_iff`: the nonempty grid faces are the simplices of the Kuhn
  triangulation.
-/

namespace Published2.Links.Kuhn

/-- **Grid faces are the simplices of the Kuhn triangulation.**  The points of a nonempty finite set
form a grid face exactly when their coordinates are the vertices of a simplex of the Kuhn
triangulation. -/
theorem isGridFace_iff {V ι : Type*} [DecidableEq (ι → ℤ)] {coord : V → ι → ℤ} {s : Finset V}
    (hs : s.Nonempty) : Canon.IsGridFace coord s ↔
      s.image coord ∈ Published3.kuhnTriangulation ι := by
  refine Iff.trans ?_ (and_iff_right (hs.image coord)).symm
  simp only [Finset.forall_mem_image, abs_sub_le_iff, sub_le_iff_le_add']
  exact ⟨fun h v hv w hw => ⟨(h v hv w hw).1, fun i => ⟨(h v hv w hw).2 i, (h w hw v hv).2 i⟩⟩,
    fun h v hv w hw => ⟨(h hv hw).1, fun i => ((h hv hw).2 i).1⟩⟩

end Published2.Links.Kuhn
