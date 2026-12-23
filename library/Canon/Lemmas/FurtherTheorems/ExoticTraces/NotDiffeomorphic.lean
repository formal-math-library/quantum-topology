/-
The interiors of the (-1)-traces of J(2, -3) and of a slice knot are not diffeomorphic.
-/
import Canon.Lemmas.Kirby.ExoticTrace.NotDiffeomorphic
import Canon.Lemmas.FurtherTheorems.ExoticTraces.Interior

/-!
# The interiors are not diffeomorphic

## Main results

* `FurtherTheorems.ExoticTraces.isOpenManifold_interior`: the interior of a knot trace is an open
  manifold.
* `FurtherTheorems.ExoticTraces.isEmpty_diffeomorph_interior`: the interior of the `(-1)`-trace of
  `J(2, -3)` is not diffeomorphic to that of a trace of a slice knot.
-/

open Kirby Kirby.ExoticTrace Metric TopologicalSpace
open scoped ContDiff Manifold

namespace FurtherTheorems.ExoticTraces

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n n' : ℤ}
  {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} [TopologicalSpace W']
  [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
  {oW' : Manifold.Orientation (𝓡∂ 4) W'} {U : Opens W} {U' : Opens W'}

/-- The interior of a knot trace is an open manifold: it is connected, without boundary and not
compact. -/
theorem isOpenManifold_interior (hW : IsKnotTrace K n W oW)
    (hU : (U : Set W) = (𝓡∂ 4).interior W) :
    ConnectedSpace U ∧ BoundarylessManifold (𝓡∂ 4) U ∧ NoncompactSpace U := by
  have := hW.t2Space
  have := hW.compactSpace
  have := hW.simplyConnectedSpace
  obtain ⟨T, -, ⟨G⟩⟩ := hW.exists_traceGluing
  exact ⟨connectedSpace_interior hU, boundarylessManifold_interior hU,
    noncompactSpace_interior hU G.boundary_nonempty⟩

/-- **The interiors are not diffeomorphic.**  The interior of a `(-1)`-trace of `J(2, -3)` is not
diffeomorphic, keeping or reversing orientations, to the interior of a trace of a slice knot. -/
theorem isEmpty_diffeomorph_interior (hK : Knot.IsDoubleTwist 2 (-3) K) (hK' : Knot.IsSlice K')
    (hW : IsKnotTrace K (-1) W oW) (hW' : IsKnotTrace K' n' W' oW')
    (hU : (U : Set W) = (𝓡∂ 4).interior W) (hU' : (U' : Set W') = (𝓡∂ 4).interior W') :
    IsEmpty (U ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U') := by
  have := hW.t2Space
  have := hW.compactSpace
  have := hW'.t2Space
  have := hW'.compactSpace
  obtain ⟨T', -, ⟨G'⟩⟩ := hW'.exists_traceGluing
  obtain ⟨S, hS⟩ := exists_sphere_surjective_homologyMap G' hK'
  exact ⟨fun Φ => not_surjective_homologyMap_doubleTwist hK hW _
    (surjective_homologyMap_interiorSphereMap hU hU' Φ.symm hS)⟩

end FurtherTheorems.ExoticTraces
