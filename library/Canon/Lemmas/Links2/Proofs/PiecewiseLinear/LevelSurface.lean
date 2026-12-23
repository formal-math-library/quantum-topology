/-
The combinatorial level surface triangulates the official level set.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere
import Canon.Lemmas.Links2.Proofs.GeometricComplex.Barycentric
import Canon.Published2.PLLevelSet

/-!
# Level surfaces of piecewise-linear functions

A function `P` without zeros on the vertices of a complex of tetrahedra has a combinatorial level
surface: its vertices are the edges of the complex from a positive vertex to a negative one, and its
triangles divide the triangle or quadrilateral in which the zero level cuts a tetrahedron. With each
such edge placed at its point of value zero this is a triangulation of the official level set.

## Main results

* `Published2.Links.PiecewiseLinear.ends_levelSet_eq`: the zero level of the proofs.
* `Published2.Links.PiecewiseLinear.levelSurface_triangulates`: the combinatorial level surface.
-/

open Geometry Canon Canon.Ends

namespace Published2.Links.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
  (P : E → ℝ)

/-- The zero level of the proofs, for the function with the values `P` at the vertices, is the
official level set over `0`. -/
theorem ends_levelSet_eq :
    Canon.Ends.levelSet K P = PLLevelSet.levelSet K (fun v => P v) 0 := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, (GeometricComplex.vertexMap_eq_linearExtension K P ⟨y, hy⟩).symm.trans h, rfl⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨x.2, (GeometricComplex.vertexMap_eq_linearExtension K P x).trans h⟩

variable [LinearOrder E] {K P}

/-- **The level surface.** Let `K` be a finite complex in which every simplex lies in a tetrahedron,
and let `P` be without zeros on its vertices. Place every vertex of the combinatorial level surface,
an edge of `K`, at the point of this edge where the function is zero. Then the triangles of the
surface are nondegenerate, two of them meet in the face spanned by their common vertices, and
together they fill the official level set over `0`. -/
theorem levelSurface_triangulates (hK : K.faces.Finite) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, P v ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ q ∈ topFaces hK 3, s ⊆ q) :
    (∀ Y ∈ levelSurface K P hK, AffineIndependent ℝ fun p : Y => cutPoint P p) ∧
      (∀ Y ∈ levelSurface K P hK, ∀ Y' ∈ levelSurface K P hK,
        convexHull ℝ (cutPoint P '' Y) ∩ convexHull ℝ (cutPoint P '' Y') =
          convexHull ℝ (cutPoint P '' ↑(Y ∩ Y'))) ∧
      ⋃ Y ∈ levelSurface K P hK, convexHull ℝ (cutPoint P '' Y) =
        PLLevelSet.levelSet K (fun v => P v) 0 := by
  obtain ⟨hind, hint⟩ := frontier_realised hK hP
  refine ⟨hind, fun Y hY Y' hY' => (hint Y hY Y' hY').antisymm (Set.subset_inter ?_ ?_), ?_⟩
  · exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_left))
  · exact convexHull_mono (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_right))
  · rw [iUnion_frontier_eq_levelSet hK hP hpure, ends_levelSet_eq]

end Published2.Links.PiecewiseLinear
