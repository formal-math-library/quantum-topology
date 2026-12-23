/-
The surface of a preferred closure is a torus.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.ClosureGenus

/-!
# The surface of a preferred closure is a torus

The surface `R̄` of a closure of a knot exterior has genus one more than the auxiliary surface, and
the auxiliary surface of a preferred closure is an annulus.

## Main results

* `GaugeAnalysis.PreferredClosure.genus_eq_one`: the genus of `R̄` is one for a preferred closure.
-/

noncomputable section

namespace GaugeAnalysis.PreferredClosure

open scoped Manifold ContDiff

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- **The surface `R̄` of a preferred closure is a torus.** -/
theorem genus_eq_one {G : Sutured.KnotClosure K oZ} (h : IsPreferredClosure G) :
    G.closure.genus = 1 := by
  rw [genus_eq_genusT_add_one, h.1]
  rfl

end GaugeAnalysis.PreferredClosure
