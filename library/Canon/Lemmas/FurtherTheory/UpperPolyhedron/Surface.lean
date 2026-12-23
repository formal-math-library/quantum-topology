/-
The surface of a combinatorial map, glued from triangles.
-/
import Canon.CombinatorialMap.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The surface of a combinatorial map

A combinatorial map is a cell decomposition of a closed surface.  The surface is glued from one
triangle for every dart.

## Main definitions

* `FurtherTheory.MapSurface.Surface`: the surface.
* `FurtherTheory.MapSurface.corner`, `FurtherTheory.MapSurface.openFace`: its vertices and faces.
-/

open Set Topology Equiv

namespace FurtherTheory.MapSurface

section Map

variable {Dart Vertex Edge Face : Type*} [Finite Dart] (P : CombinatorialMapB Dart Vertex Edge Face)

/-- Every dart has a triangle in the face on its left: the corners are the vertex at which the dart
starts, the one at which it ends, and the centre of the face.  It is **glued** to the triangle of
the other end of the edge along this edge, and to that of the next dart of the face along the
segment from the vertex between them to the centre. -/
def Glued (p q : (_ : Dart) × stdSimplex ℝ (Fin 3)) : Prop :=
  (∀ i, q.2 i = p.2 (swap 0 1 i)) ∧
    (p.2 2 = 0 ∧ q.1 = P.flip p.1 ∨ p.2 0 = 0 ∧ q.1 = (P.rot⁻¹ * P.flip) p.1)

/-- The **surface** of a combinatorial map, glued from the triangles of the darts. -/
def Surface : Type _ := Quot (Glued P)

instance : TopologicalSpace (Surface P) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The point with given barycentric coordinates in the triangle of a dart. -/
def point (d : Dart) (x : stdSimplex ℝ (Fin 3)) : Surface P := Quot.mk _ ⟨d, x⟩

/-- The vertex at which a dart starts, as a point of the surface. -/
noncomputable def corner (d : Dart) : Surface P := point P d (stdSimplex.vertex 0)

/-- The open face `F`. -/
def openFace (F : Face) : Set (Surface P) := {b | ∃ d x, P.face d = F ∧ 0 < x 2 ∧ point P d x = b}

end Map

section Coloured

variable {Dart Vertex Edge White Shaded : Type*} [Finite Dart]
  (P : CombinatorialMapB Dart Vertex Edge (White ⊕ Shaded))

/-- The open shaded faces with the vertices. -/
def shadedPart : Set (Surface P) := range (corner P) ∪ ⋃ F, openFace P (.inr F)

/-- The open white faces. -/
def whitePart : Set (Surface P) := ⋃ W, openFace P (.inl W)

end Coloured

end FurtherTheory.MapSurface
