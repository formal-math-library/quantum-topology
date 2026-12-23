import Canon.FurtherTheory.StolzTeichner.CSManifold
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Separation.Regular

/-!
# The reduced manifold

## Main definitions

* `FurtherTheory.CSManifold.chartedSpace`: the reduced manifold of a supermanifold of dimension
  `p|q` is locally homeomorphic to `ℝ^p`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable (M : CSManifold.{u})

/-- The reduced manifold of a supermanifold of dimension `p|q` is locally homeomorphic to `ℝ^p`. -/
abbrev chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin M.evenDim)) M.space :=
  let t x := (M.locallyTrivial x).choose
  let e (x : M.space) : OpenPartialHomeomorph M.space (EuclideanSpace ℝ (Fin M.evenDim)) :=
    (((t x).domain.openPartialHomeomorphSubtypeCoe
      ⟨⟨x, (M.locallyTrivial x).choose_spec⟩⟩).symm.trans
        (t x).chart.toOpenPartialHomeomorph).trans ((t x).image.openPartialHomeomorphSubtypeCoe
        ⟨(t x).chart ⟨x, (M.locallyTrivial x).choose_spec⟩⟩)
  { atlas := range e
    chartAt := e
    mem_chart_source := fun x => by
      simp [e, t, (M.locallyTrivial x).choose_spec]
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }

instance : LocallyCompactSpace M.space :=
  let := M.chartedSpace
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin M.evenDim)) M.space

end FurtherTheory.CSManifold

end
