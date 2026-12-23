/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Surface.GraphMarking
import Canon.Surface.Marking

/-!
# The tripod form of a standard marking

A standard marking has in each of its pairs of pants a triangle of seams.  A marking by graphs has
there a tripod.  It is the tripod form of the first marking when the tripod joins the middle of the
triangle to the three vertices, in some standard chart of each pair of pants.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar

noncomputable section

namespace FurtherNotions.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- The marking `N` by graphs is a *tripod form* of the marking `M`: it has the same cuts and the
same marked points, and every pair of pants has a standard chart of `M` in which the edges of `N`
are the segments from the middle `-i` of the triangle of seams to its three vertices.  The
distinguished edges of `N` are arbitrary. -/
def IsTripodForm (M : Surface.Marking X) (N : FurtherTheory.Marking X) : Prop :=
  N.curves = M.curves ∧ N.points = M.points ∧
    ∀ x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ, ∃ φ, M.IsStandardChart φ ∧
      x ∈ φ '' openHoledDisc 2 pantsHoles ∧
      seamsIn N.edges (φ '' openHoledDisc 2 pantsHoles) =
        (fun p => φ '' segment ℝ (-Complex.I) p) '' vertices 2 pantsHoles

end FurtherNotions.LegoGraph
