import Canon.Lemmas.Links3.Proofs.Manifold.ConvexPolyhedron
import Canon.Lemmas.Port.Manifold.PL.Cells

/-!
# Intersections of closed half-spaces

The set `Port.halfSpaceInter L` on which finitely many continuous affine functions are nonnegative
is a closed convex polyhedron, and every closed convex polyhedron is of this form.

## Main results

* `Published3.Links.PortPolyhedron.exists_halfSpaceInter_eq_iff`
* `Published3.Links.PortPolyhedron.exists_halfSpaceInter_eq_iff_isConvexPolyhedron`
-/

namespace Published3.Links.PortPolyhedron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- **Convex polyhedra.** The sets on which finitely many continuous affine functions are
nonnegative are the closed convex polyhedra. -/
theorem exists_halfSpaceInter_eq_iff :
    (∃ L : Finset (E →ᴬ[ℝ] ℝ), Port.halfSpaceInter L = s) ↔ IsConvexPolyhedron s ∧ IsClosed s :=
  Links.exists_halfSpaceInter_eq_iff

/-- In a finite-dimensional space they are the convex polyhedra. -/
theorem exists_halfSpaceInter_eq_iff_isConvexPolyhedron [FiniteDimensional ℝ E] :
    (∃ L : Finset (E →ᴬ[ℝ] ℝ), Port.halfSpaceInter L = s) ↔ IsConvexPolyhedron s :=
  Links.exists_halfSpaceInter_eq_iff_isConvexPolyhedron

end Published3.Links.PortPolyhedron
