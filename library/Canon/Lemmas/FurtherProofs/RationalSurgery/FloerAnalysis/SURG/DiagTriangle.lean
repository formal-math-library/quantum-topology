/-
The product of the triangles beside a generator of the winding diagram.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# The triangle beside a generator

The product of the conformal triangles beside a generator `σ` of the knot's diagram is a
holomorphic Whitney triangle from the generator of the winding diagram with `k` full turns,
through the distinguished point, to `σ`.  A holomorphic triangle with these vertices that avoids
inside a dense set of the points outside the images of the triangles in the bands is this product.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- A point of a torus has its points on the curves. -/
theorem mem_circleSet_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ c)) {q : S}
    (hq : q ∈ points x) : q ∈ circleSet c := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
  exact mem_iUnion.2 ⟨i, hp i⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
