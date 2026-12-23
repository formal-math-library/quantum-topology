import Canon.Lemmas.Skein.Closure.Cut
import Canon.Published2.IdealGluing

/-!
# The triangulation of a closed up family of ideal triangles

The proofs close up a family of ideal triangles with free sides by gluing fans of new triangles to
the free sides, and triangulate the resulting surface by all these triangles. This is the official
triangulation of the surface that is glued from ideal triangles.
-/

namespace Published2.Links.IdealGluing

open Surface Surface.IdealRealization

variable {F E : Type*} [Finite F] {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]

/-- **The triangulation of the closure.** For every closure pattern `P` the triangulation that the
proofs give to the closed up surface is the official triangulation of a surface glued from ideal
triangles, for the labelling of the old triangles and of the triangles of the fans. Here no label is
carried by three sides and every label is carried by a side. -/
theorem closure_triangulation (P : ClosurePattern side) (h : ∀ e, ∃ f k, side f k = e) :
    P.triangulation h =
      Published2.IdealGluing.triangulation P.side (P.side_surjective h)
        (P.sideLeTwo_side hs.out) :=
  rfl

end Published2.Links.IdealGluing
