import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Diffeomorphisms supported in a connected set

A diffeomorphism of a manifold which is the identity outside a closed set `C`, contained in a
preconnected set `D` that is not exhausted by `C`, preserves every orientation: it does so near
the points where it is the identity, and the condition propagates along `D`.  This applies to
Dehn twists and to their extensions to a handlebody, which are supported in an annulus or in a
solid cylinder.

## Main results

* `FurtherProofs.DInvariant.Manifold.Orientation.preservesAt_of_eventuallyEq_id`: a map that is
  the identity near a point preserves orientation there. -/

open Set Filter Topology

open scoped Manifold

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A self-map of a manifold which is the identity near a point preserves every orientation at
that point. -/
theorem Orientation.preservesAt_of_eventuallyEq_id (o : Manifold.Orientation I M) {f : M → M} {x :
    M}
    (h : f =ᶠ[𝓝 x] id) : o.PreservesAt o f x :=
  (o.preservesAt_id x).congr_of_eventuallyEq h.symm

end FurtherProofs.DInvariant.Manifold
