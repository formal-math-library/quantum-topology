/-
The genus of the surface of a closure of a knot exterior.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.BoundaryEuler
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Lemmas.TopManifold.Boundary
import Canon.Sutured.KnotClosure

/-!
# The genus of the surface of a closure

The boundary of a knot exterior is a torus, so its two sides `R₊` and `R₋` have Euler
characteristic zero in any closure, and `R̄` has genus one more than the auxiliary surface.

## Main results

* `GaugeAnalysis.PreferredClosure.eulerCharacteristic_boundary_exterior`: the boundary of a knot
  exterior has Euler characteristic zero.
* `GaugeAnalysis.PreferredClosure.genus_eq_of_isKnotExterior`: the genus of `R̄`.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.PreferredClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {K : Knot.Link (𝓡 3) Z 1}

omit [IsManifold (𝓡 3) ∞ Z] in
/-- The boundary of a space that is embedded onto the exterior of a knot has Euler characteristic
zero. -/
theorem eulerCharacteristic_boundary_exterior {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {j : M → Z} (T : Knot.Tube K)
    (hj : Topology.IsEmbedding j) (hr : range j = T.exterior) :
    eulerCharacteristic ((𝓡∂ 3).boundary M) = 0 := by
  let e : M ≃ₜ T.exterior := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  have h : (𝓡∂ 3).boundary M = e ⁻¹' TopManifold.boundary 3 T.exterior := by
    rw [TopManifold.preimage_boundary, TopManifold.boundary_eq_modelBoundary]
  obtain ⟨hC, -⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  obtain ⟨-, hT⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (hC.of_homeomorph (Homeomorph.prodPUnit Circle))
  rw [h, eulerCharacteristic_eq_of_homeomorph ((e.sets rfl).trans T.boundaryHomeomorph.symm), hT]

/-- The surface `R̄` of a closure of the exterior of a knot has genus one more than the auxiliary
surface. -/
theorem genus_eq_of_isKnotExterior {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o} {j : M → Z}
    {oZ : Manifold.Orientation (𝓡 3) Z} (h : γ.IsKnotExterior K j oZ) {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
    {oY : Manifold.Orientation I Y} (C : γ.Closure oY) : C.genus = C.genusT + 1 := by
  obtain ⟨T, hj, -, -, hr, hn, ht, -⟩ := h
  have h0 := γ.eulerCharacteristic_boundary ht
  rw [eulerCharacteristic_boundary_exterior T hj hr, ← C.eulerCharacteristic_rPlus_eq_rMinus] at h0
  have h1 : eulerCharacteristic γ.rPlus = 0 := by linarith
  rw [C.genus_eq, h1, hn]
  omega

/-- The same for the data of a knot. -/
theorem genus_eq_genusT_add_one {oZ : Manifold.Orientation (𝓡 3) Z} (G : Sutured.KnotClosure K oZ) :
    G.closure.genus = G.closure.genusT + 1 :=
  genus_eq_of_isKnotExterior G.isKnotExterior G.closure

end GaugeAnalysis.PreferredClosure
