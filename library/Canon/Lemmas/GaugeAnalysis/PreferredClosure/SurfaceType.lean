/-
The surface of a closure of a knot exterior is a closed surface.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.ClosureGenus
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.Knot.LinkFilling.Basic
import Canon.Lemmas.Sutured.ClosureGenus

/-!
# The surface of a closure of a knot exterior

The exterior of a knot in a connected 3-manifold is balanced as soon as it has a closure, so the
surface `R̄` of the closure is a closed connected surface, of genus one more than the auxiliary
surface.

## Main results

* `GaugeAnalysis.PreferredClosure.isBalanced_of_isKnotExterior`: the exterior is balanced.
* `GaugeAnalysis.PreferredClosure.isOfType_surface_of_isKnotExterior`: the surface.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.PreferredClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [ConnectedSpace Z] {K : Knot.Link (𝓡 3) Z 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {j : M → Z} {oZ : Manifold.Orientation (𝓡 3) Z} {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation I Y}

/-- The exterior of a knot in a connected 3-manifold is balanced if it has a closure. -/
theorem isBalanced_of_isKnotExterior (h : γ.IsKnotExterior K j oZ) (C : γ.Closure oY) :
    γ.IsBalanced := by
  obtain ⟨T, hj, -, -, hr, hn, -⟩ := h
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Z
  have : PathConnectedSpace Z := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 <|
    K.complementOf_univ ▸ T.isPathConnected_complementOf Finset.univ
  have := T.pathConnectedSpace_exterior
  let e : M ≃ₜ T.exterior := hj.toHomeomorph.trans (.setCongr hr)
  have := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have h : (𝓡∂ 3).boundary M = e ⁻¹' TopManifold.boundary 3 T.exterior := by
    rw [TopManifold.preimage_boundary, TopManifold.boundary_eq_modelBoundary]
  let f := ((e.sets h).trans T.boundaryHomeomorph.symm).symm
  have hB := (isConnected_iff_connectedSpace.2 (f.surjective.connectedSpace f.continuous)).2
  let i : Fin γ.numAnnuli := ⟨0, hn ▸ Nat.two_pos⟩
  have hi : γ.collar i (1, 0) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
  refine ⟨fun x => ⟨_, ?_, hi⟩, C.eulerCharacteristic_rPlus_eq_rMinus, fun x hx =>
    ⟨_, ?_, mem_iUnion.2 ⟨i, (1, 0), by simp, rfl⟩⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  · rwa [hB.connectedComponentIn hx]

/-- The surface `R̄` of a closure of the exterior of a knot in a connected 3-manifold is a closed
connected surface of genus one more than the auxiliary surface. -/
theorem isOfType_surface_of_isKnotExterior [BoundarylessManifold I Y]
    (h : γ.IsKnotExterior K j oZ) (C : γ.Closure oY) :
    Surface.IsOfType C.surface (C.genusT + 1) 0 0 :=
  (C.isOfType_surface_iff (isBalanced_of_isKnotExterior h C)).2
    (mod_cast genus_eq_of_isKnotExterior h C)

end GaugeAnalysis.PreferredClosure
