/-
Points of the charts of the graphs for stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedBranch
import Canon.Lemmas.GromovWitten.VirtualClass.RootCriterion
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLaws

/-!
# The charts of the graphs cover the stable maps

Every stable map to the sphere without branch points on the circle `|z| = 1` is the stable map of a
point in the chart of a numbered graph.

## Main results

* `GromovWitten.FixedMaps.exists_isChartMap_of_notMem`
-/

open Set StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- **The charts of the graphs cover** the stable maps without branch points on the circle
`|z| = 1`. -/
theorem exists_isChartMap_of_notMem {g d : ℕ} (hd : 0 < d) {f : StableMap g 0 d}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → (z : OnePoint ℂ) ∉ branchPoints f.curve f.toFun) :
    ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e) (y : GraphChart Γ hd), IsChartMap y f := by
  classical
  obtain ⟨a, b, e, Γ, P, R, D, j, hR, hD, hP, h⟩ := exists_graph_isGraphGlued f hf
  have hX (v) := isComplete_graphModel (Γ := Γ) (v := v) hd
  choose y hy using fun v => (hX v).exists_of_isStable (hP v) fun i =>
    (hD v).isRootVector (zero_lt_one.trans hR) i
  refine ⟨a, b, e, Γ, ⟨y, fun v => ⟨(hX v).mem_zeros (hy v), fun z hz => ?_⟩⟩, P, _, R, D, j, hR,
    hy, hD, fun v i => rfl, h⟩
  by_contra hz1
  have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (not_lt.1 hz1))
  have h1 := Multiset.mem_map_of_mem ((↑) : ℂ → OnePoint ℂ) hz
  rw [← (hX v).branchPoints_eq (hy v), Multiset.mem_filter, ← Multiset.one_le_count_iff_mem,
    (hD v).count_branchPoints hR ?_ (OnePoint.coe_ne_infty z)] at h1
  · omega
  · rw [sphereInv_coe_of_ne hz0, coe_mem_sphereDisc, norm_inv]
    exact (inv_le_one_of_one_le₀ (not_lt.1 hz1)).trans_lt hR

end GromovWitten.FixedMaps
