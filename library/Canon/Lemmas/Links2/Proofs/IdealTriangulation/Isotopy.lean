/-
Isotopy of ideal triangulations of a marked surface and of its punctured surface.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.TriangulationIsotopy
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured

/-!
# Isotopic ideal triangulations

Two ideal triangulations of a marked surface are the same up to an isotopy and a renumbering of
their edges (`Canon.IdealTriangulation.IsReindexing`) exactly when the triangulations of the
punctured surface by glued ideal triangles with the same edges are isotopic along this renumbering
(`Surface.IdealTriangulation.IsIsotopic`).  The first notion asks for an isotopy of the compact
surface relative to the marked points, the second for one of the punctured surface.

## Main results

* `Published2.Links.IdealTriangulation.isReindexing_iff_isIsotopic`: for all triangulations.
* `Published2.Links.IdealTriangulation.isIsotopic_iff_isIsotopic`: the case of equal numbers.
-/

namespace Published2.Links.IdealTriangulation

variable {M : Canon.MarkedSurface} (T T' : Canon.IdealTriangulation M)

/-- **Isotopy with renumbered edges.** For all ideal triangulations `T` and `T'` of a marked surface
and every bijection `σ` from the edges of `T'` to those of `T`, the triangulation `T'` is `T` with
its edges renumbered by `σ`, up to one isotopy relative to the marked points, if and only if the
triangulations of the punctured surface with the same edges are isotopic, the edge `i` of the one
corresponding to the edge `σ i` of the other. -/
theorem isReindexing_iff_isIsotopic (σ : Fin T'.numEdges ≃ Fin T.numEdges) :
    T.IsReindexing T' σ ↔ (toOfficial T').IsIsotopic (toOfficial T) σ :=
  SharedLemmasB.TriangulationIsotopy.isReindexing_iff (e := Equiv.refl _) (e' := Equiv.refl _)
    (fun i => (image_edgeSet_toOfficial T' i).symm) (fun i => (image_edgeSet_toOfficial T i).symm) σ

/-- Two ideal triangulations of a marked surface are isotopic, each edge going to the edge with the
same number, if and only if they have equally many edges and the triangulations of the punctured
surface with the same edges are isotopic in this way. -/
theorem isIsotopic_iff_isIsotopic :
    T.IsIsotopic T' ↔ ∃ h : T'.numEdges = T.numEdges,
      (toOfficial T').IsIsotopic (toOfficial T) (finCongr h) :=
  exists_congr fun h => isReindexing_iff_isIsotopic T T' (finCongr h)

end Published2.Links.IdealTriangulation
