/-
The open cells of an ideal triangulation of a marked surface: the notions used in the proofs and the
official ones.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Points
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Closed
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeRegion
import Canon.Published2.IdealTriangulation.Cells

/-!
# Open faces, the skeleton and the open star of an edge

For an ideal triangulation `T` of a marked surface the proofs use its open faces, its skeleton and
the region of an edge, all subsets of the surface. They are the official open faces, 1-skeleton and
open star of the triangulation `toClosed T` by closed triangles.

## Main results

* `Published2.Links.IdealTriangulation.openFace_toClosed`: the open faces agree.
* `Published2.Links.IdealTriangulation.openEdge_toClosed`: the open edges agree.
* `Published2.Links.IdealTriangulation.skeleton_toClosed`: the skeletons agree.
* `Published2.Links.IdealTriangulation.edgeStar_toClosed`: the region of an edge is its open star.
-/

open Set

namespace Published2.Links.IdealTriangulation

open Surface (toSimplex ofSimplex)

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The open faces of an ideal triangulation in the sense of the proofs are the official ones. -/
theorem openFace_toClosed (f : Fin T.numFaces) :
    Published2.IdealTriangulation.openFace (toClosed T) f = T.openFace f := by
  obtain ⟨h, -, -, hi, -, hf⟩ := exists_faceMap_toClosed T f
  rw [Canon.IdealTriangulation.openFace, ← hi.image_eq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hf]
    refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
    rw [Surface.mem_stdTriangleInterior_iff]
    exact (planeToTriangle_planePoint x.2).symm ▸ hx
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' := Surface.mem_stdTriangleInterior_iff.1 hz
    refine ⟨⟨Surface.planeToTriangle z, (Surface.planeToTriangle_mem_of_pos hz').1⟩, hz', ?_⟩
    rw [hf]
    exact congrArg _ (congrArg h (planePoint_planeToTriangle z))

/-- The open edges of an ideal triangulation in the sense of the proofs are the official ones. -/
theorem openEdge_toClosed (i : Fin T.numEdges) :
    Published2.IdealTriangulation.openEdge (toClosed T) i = (T.edge i).inner := by
  rw [← image_edgeSet_toOfficial]
  ext y
  constructor
  · rintro ⟨f, k, hk, x, hx, rfl⟩
    refine ⟨_, ⟨f, k, ofSimplex x (Published2.IdealTriangulation.not_exists_eq_one_of_side hx), ?_,
      (hx _).2 rfl, rfl⟩, (faceMap_toClosed_toSimplex T f _).symm⟩
    rw [toOfficial_side, ← toClosed_side, hk]
  · rintro ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    have hpos := Surface.idealTriangle_pos_of_side x.2 hx
    refine ⟨f, k, by rw [toClosed_side, ← toOfficial_side, hk], toSimplex x, fun j => ⟨fun hj => ?_,
      fun hj => hj ▸ hx⟩, faceMap_toClosed_toSimplex T f x⟩
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
    exacts [absurd hj hpos.1.ne', absurd hj hpos.2.ne', rfl]

/-- The skeleton of an ideal triangulation in the sense of the proofs is the official 1-skeleton. -/
theorem skeleton_toClosed :
    Published2.IdealTriangulation.skeleton (toClosed T) = T.skeleton := by
  rw [Published2.IdealTriangulation.skeleton, Canon.IdealTriangulation.skeleton]
  simp only [openEdge_toClosed]

/-- The region of an edge in the sense of the proofs is the official open star of the edge. -/
theorem edgeStar_toClosed (i : Fin T.numEdges) :
    Published2.IdealTriangulation.edgeStar (toClosed T) i = T.edgeRegion i := by
  rw [Published2.IdealTriangulation.edgeStar, Canon.IdealTriangulation.edgeRegion,
    openEdge_toClosed, iUnion_prod']
  simp only [openFace_toClosed, toClosed_side, iUnion_exists]

end Published2.Links.IdealTriangulation
