/-
Product surfaces with a product curve in the cylinder over a three-manifold.
-/
import Canon.Lemmas.InstantonFloer.CylinderSurface

/-!
# Product curves in the cylinder over a three-manifold

Let `Y` be a closed three-manifold, `K` a set of points of `Y` and `C` a closed set that is, away
from `K`, cut out by two coordinates in charts of `Y` and that ends on `K` normally: near a point
of `C ∩ K` a chart of `Y` shows `K` as a coordinate axis and `C` as a half-line of another axis.
Then in the cylinder `[0, 1] × Y` the product `[0, 1] × C` is a surface with corners that meets
the product `[0, 1] × K` along arcs, normally, and the two ends of the cylinder in the two
copies of `C`.

* `InstantonFloer.isCobordismCurve_cylinderOver`: the clauses for `[0, 1] × C` in the cylinder
  over `Y`, with the surface `[0, 1] × K` and no transverse points.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer

open OrientedCylinder

/-- In the cylinder over a closed three-manifold, the product `[0, 1] × C` with the surface
`[0, 1] × K`: it is closed; away from the surface it is cut out by the last two coordinates of a
chart; it meets the two ends of the cylinder in the two copies of `C`; and at each of its points
on the surface a chart shows the surface as the plane of the first two coordinates and the
product as a half-plane normal to it (no point is a transverse point). -/
theorem isCobordismCurve_cylinderOver (M : BordismB.ClosedOrientedManifold 3)
    {K C : Set M.carrier} (hC : IsClosed C)
    (h1 : ∀ x ∈ C \ K, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier, x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ C ↔ φ y 1 = 0 ∧ φ y 2 = 0)
    (h2 : ∀ k ∈ C ∩ K, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier, k ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
        (y ∈ C ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1)) :
    IsClosed (cylinderOver C : Set (Space 3 M.carrier)) ∧
      (∀ x ∈ (cylinderOver C : Set (Space 3 M.carrier)) \ cylinderOver K,
        ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 M.carrier), x ∈ φ.source ∧
          ∀ y ∈ φ.source, y ∈ (cylinderOver C : Set (Space 3 M.carrier)) ↔
            (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
      (BordismB.cylinder M).toCobordism.incl ⁻¹' (cylinderOver C : Set (Space 3 M.carrier)) =
        Sum.inl '' C ∪ Sum.inr '' C ∧
      ∃ F : Finset (Space 3 M.carrier),
        ∀ x ∈ (cylinderOver C : Set (Space 3 M.carrier)) ∩ cylinderOver K,
          (x ∈ F ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 M.carrier),
            x ∈ φ.source ∧ ∀ y ∈ φ.source,
              (y ∈ (cylinderOver K : Set (Space 3 M.carrier)) ↔
                (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
              (y ∈ (cylinderOver C : Set (Space 3 M.carrier)) ↔
                (φ y).1 0 = (φ x).1 0 ∧ (φ y).1 1 = (φ x).1 1)) ∨
          (x ∉ F ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 M.carrier),
            x ∈ φ.source ∧ ∀ y ∈ φ.source,
              (y ∈ (cylinderOver K : Set (Space 3 M.carrier)) ↔
                (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
              (y ∈ (cylinderOver C : Set (Space 3 M.carrier)) ↔
                (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2)) := by
  refine ⟨isClosed_cylinderOver hC, fun x hx => ?_, preimage_incl_cylinderOver M C,
    ∅, fun x hx => Or.inr ⟨Finset.notMem_empty x, ?_⟩⟩
  · obtain ⟨φ, hφ, hxφ, hφC⟩ := h1 _ hx
    refine ⟨prodChart (toProd x).1 φ, prodChart_mem_maximalAtlas _ hφ,
      (mem_prodChart_source _ _ _).2 ⟨mem_chart_source _ _, hxφ⟩, fun q hq => ?_⟩
    obtain ⟨-, hq2⟩ := (mem_prodChart_source _ _ _).1 hq
    rw [mem_cylinderOver, hφC _ hq2, ← prodChart_apply_succ (toProd x).1 φ q 1,
      ← prodChart_apply_succ (toProd x).1 φ q 2]
    exact Iff.rfl
  · obtain ⟨φ, hφ, hxφ, hφK⟩ := h2 _ hx
    refine ⟨prodChart (toProd x).1 φ, prodChart_mem_maximalAtlas _ hφ,
      (mem_prodChart_source _ _ _).2 ⟨mem_chart_source _ _, hxφ⟩, fun q hq => ?_⟩
    obtain ⟨-, hq2⟩ := (mem_prodChart_source _ _ _).1 hq
    rw [mem_cylinderOver, mem_cylinderOver, (hφK _ hq2).1, (hφK _ hq2).2,
      ← prodChart_apply_succ (toProd x).1 φ q 0, ← prodChart_apply_succ (toProd x).1 φ q 1,
      ← prodChart_apply_succ (toProd x).1 φ q 2]
    exact ⟨Iff.rfl, Iff.rfl⟩

end InstantonFloer
