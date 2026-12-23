/-
The test for vertex links on lists of coordinates and the official vertex links.
-/
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Lemmas.NormalSurfaces.LinkSurface

/-!
# Vertex links, as a test on lists

The test `NormalSurfaces.isLinkListAt` of the proofs reads a gluing of all faces of `n` tetrahedra
and ten numbers for each tetrahedron from two lists.  It succeeds exactly for the coordinates of the
official link `TetrahedralGluing.IsVertexLink` of the given vertex.

## Main results

* `Published2.Links.NormalSurface.isLinkListAt_iff_isVertexLink`: on the coordinates of a surface
  the test says whether this surface is the link.
* `Published2.Links.NormalSurface.isLinkListAt_iff_exists_isVertexLink`: for all lists the test says
  whether they are the coordinates of a link.
-/

open NormalSurface NormalSurfaces

namespace Published2.Links.NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The test compares the numbers read from a list with the coordinates of a vertex link. -/
theorem isLinkListAt_iff_eq_linkCoordinates (l : List ℕ) (t : Fin n) (a : Fin 4) :
    isLinkListAt g.numberList l (4 * t + a) = true ↔
      (fun p : Fin n × Fin 10 => coordAt l p.1 p.2) = g.linkCoordinates (g.vertex t a) := by
  rw [← isLinkListAt_iff (t, a)]
  simp only [isLinkListAt, TetrahedralGluing.headI_numberList, allBelow_iff_forall_fin,
    coordAt_coordinateList]

/-- **The test for vertex links on the coordinates of a surface.** Let `S` be a surface in the space
glued from the tetrahedra of `g` whose piece coordinates are read from the list `l`.  The test
`isLinkListAt` succeeds at the corner `a` of the tetrahedron `t` exactly when `S` is the link of the
vertex at this corner. -/
theorem isLinkListAt_iff_isVertexLink {S : Set g.space} {l : List ℕ}
    (hS : g.HasPieceCoordinates S fun p => coordAt l p.1 p.2) (t : Fin n) (a : Fin 4) :
    isLinkListAt g.numberList l (4 * t + a) = true ↔ g.IsVertexLink (g.vertex t a) S := by
  rw [isLinkListAt_iff_eq_linkCoordinates]
  constructor
  · intro h
    refine isVertexLink_of_hasPieceCoordinates (h ▸ hS) fun h0 => ?_
    simpa [TetrahedralGluing.linkCoordinates] using congrFun h0 (t, a.castLE (by norm_num))
  · exact fun h => hS.unique g h.hasPieceCoordinates

/-- **The test for vertex links on all lists.** The test `isLinkListAt` succeeds on the list `l` at
the corner `a` of the tetrahedron `t` exactly when the numbers read from `l` are the piece
coordinates of a link of the vertex at this corner. -/
theorem isLinkListAt_iff_exists_isVertexLink (l : List ℕ) (t : Fin n) (a : Fin 4) :
    isLinkListAt g.numberList l (4 * t + a) = true ↔
      ∃ S, g.IsVertexLink (g.vertex t a) S ∧
        g.HasPieceCoordinates S fun p => coordAt l p.1 p.2 :=
  ⟨fun h => ⟨_, isVertexLink_linkSet g t a, (isLinkListAt_iff_eq_linkCoordinates g l t a).1 h ▸
    (isVertexLink_linkSet g t a).hasPieceCoordinates⟩,
    fun ⟨_, hS, hl⟩ => (isLinkListAt_iff_isVertexLink g hl t a).2 hS⟩

end Published2.Links.NormalSurface
