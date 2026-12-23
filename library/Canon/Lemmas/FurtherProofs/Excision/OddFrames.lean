/-
Bundles over a neighbourhood of an odd surface are not trivial.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddSurface

/-!
# Sections near an odd surface

A closed oriented surface in a bifold of dimension three misses the singular set and meets the curve
of a marked bundle in an odd number of points.  Then the bundle has no two sections near the surface
with imaginary values which are independent everywhere: they would be a frame, so that the bundle
would have a flat connection with parallel sections.

## Main result

* `FurtherProofs.Orbifold.Official.exists_not_linearIndependent_of_odd`
-/

open scoped Manifold Quaternion Topology
open Set InstantonWeb InstantonFloer

namespace FurtherProofs.Orbifold.Official

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {c : MarkedConnection A univ w}

/-- **Two sections** with imaginary values are dependent somewhere near an odd surface. -/
theorem exists_not_linearIndependent_of_odd (hK : IsClosed K) {U S : Set M} (hU : IsOpen U)
    (hSU : S ⊆ U) (hSK : Disjoint S K) {G : Finset S} (hG : IsTransverseSurface w S G)
    (hG' : Odd G.card) {f f' : Bifold A → ℍ[ℝ]}
    (hf : ∀ x ∈ U, (quaternionBundle g ho hA c.isConnection).IsSmoothAt f x ∧ (f x).re = 0)
    (hf' : ∀ x ∈ U, (quaternionBundle g ho hA c.isConnection).IsSmoothAt f' x ∧ (f' x).re = 0) :
    ∃ x ∈ U, ¬LinearIndependent ℝ ![f x, f' x] := by
  by_contra! h
  have hS : IsClosed (X := Bifold A) S := hG.1.isClosed
  obtain ⟨a, u, ha, hu⟩ := QuaternionBundle.exists_isConnection_of_linearIndependent
    (F := quaternionBundle g ho hA c.isConnection) hU hS hSU hf hf' h
  obtain ⟨V, hV, hSV, hVu⟩ := eventually_nhdsSet_iff_exists.1 hu
  exact not_odd_of_covForm_eq_zero g ho hA hK hV hSV ha (fun y hy => (hVu y hy).1)
    (fun y hy => (hVu y hy).2) (.inr ⟨hSK, G, hG, hG'⟩)

end FurtherProofs.Orbifold.Official
