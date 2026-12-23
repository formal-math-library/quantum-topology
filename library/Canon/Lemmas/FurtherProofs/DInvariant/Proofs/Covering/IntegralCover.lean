import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Connected infinite cyclic covers of spaces with infinite cyclic first homology
-/

open CategoryTheory

namespace FurtherProofs.DInvariant

/-- A space in which every point lies in the domain of a chart with values in `H`, with all such
charts as its atlas. -/
@[reducible]
noncomputable def ChartedSpace.ofForallExistsChart (H : Type*) [TopologicalSpace H] (M : Type*)
    [TopologicalSpace M] (h : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M H, x ∈ Φ.source) :
    ChartedSpace H M where
  atlas := Set.univ
  chartAt x := (h x).choose
  mem_chart_source x := (h x).choose_spec
  chart_mem_atlas _ := Set.mem_univ _

end FurtherProofs.DInvariant
