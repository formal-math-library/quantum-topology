/-
The gluing scheme of an ideal triangulation of a marked surface, in the proofs and in the official
form.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Closed
import Canon.Lemmas.Links2.Proofs.PolygonScheme.Basic
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Scheme
import Canon.Published2.IdealTriangulation.Scheme

/-!
# The gluing scheme of an ideal triangulation

The edges of an ideal triangulation in the sense of the proofs are parametrised, which directs them.
With these directions its scheme of triangles, `Canon.IdealTriangulation.scheme`, is the official
gluing scheme `Published2.IdealTriangulation.scheme` of the triangulation by closed triangles.

## Main definitions and results

* `Published2.Links.IdealTriangulation.edgeDirection`: the directions of the edges.
* `Published2.Links.IdealTriangulation.scheme_edgeDirection`: the two schemes agree.
-/

universe u

namespace Published2.Links.IdealTriangulation

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The directions of the edges given by their parametrisations: an edge runs counterclockwise
around a triangle when it starts where the side of the triangle starts. -/
noncomputable def edgeDirection : Published2.IdealTriangulation.EdgeDirection (toClosed T) where
  isCounterclockwise := T.sense
  ne_of_side_eq f k g l hne h := by
    rw [toClosed_side] at h
    rw [T.sense_eq_not (p := (f, k)) (q := (g, l)) hne h]
    exact Bool.not_ne_self _

/-- The triangles of the scheme have sides. -/
theorem word_scheme_ne_nil (f : Fin T.numFaces) :
    (Canon.IdealTriangulation.scheme.{u} T).word f ≠ [] :=
  List.ne_nil_of_length_eq_add_one (Canon.IdealTriangulation.length_word_scheme.{u} T f)

/-- **The scheme of triangles of an ideal triangulation is its official gluing scheme**, for the
directions given by the parametrisations of the edges. -/
theorem scheme_edgeDirection :
    (PolygonScheme.toVoltage (Canon.IdealTriangulation.scheme.{u} T)
        (word_scheme_ne_nil T)).toPolygonalPresentation =
      Published2.IdealTriangulation.scheme (edgeDirection T) := by
  simp only [PolygonScheme.toVoltage, Published2.IdealTriangulation.scheme, toClosed_side]
  congr 1

end Published2.Links.IdealTriangulation
