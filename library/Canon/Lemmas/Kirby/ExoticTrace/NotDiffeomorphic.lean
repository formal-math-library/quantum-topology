/-
The (-1)-traces of J(2, -3) and P(3, -3, -8) are not diffeomorphic.
-/
import Canon.Lemmas.Khovanov.CableBound.KinkedMirrorBound
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Obstruction
import Canon.Lemmas.Knot.PretzelRibbon.Main

/-!
# The traces are not diffeomorphic

The pretzel knot `P(3, -3, -8)` is slice, so a diffeomorphism of its trace with the `(-1)`-trace of
`J(2, -3)` would make the Khovanov homology of the cables of the mirror of `J(2, -3)` larger than
it is.

## Main results

* `Kirby.ExoticTrace.isEmpty_diffeomorph_doubleTwist_slice`: against the trace of any slice knot.
* `Kirby.ExoticTrace.isEmpty_diffeomorph_doubleTwist_pretzel`: against `P(3, -3, -8)`.
-/

open Metric
open AlgebraicTopology (singularChainMap)
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {oW : Manifold.Orientation (𝓡∂ 4) W} {n' : ℤ}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) 1 W'] {oW' : Manifold.Orientation (𝓡∂ 4) W'}

/-- **No sphere generates the homology of the trace.**  No sphere smoothly embedded in the interior
of a `(-1)`-trace of `J(2, -3)` has a class that generates the second homology. -/
theorem not_surjective_homologyMap_doubleTwist (hK : Knot.IsDoubleTwist 2 (-3) K)
    (hW : IsKnotTrace K (-1) W oW) (S : InteriorSphere W) :
    ¬ Function.Surjective (HomologicalComplex.homologyMap
      (singularChainMap ℤ (⟨S.toFun, S.continuous⟩ : C(OnePoint ℂ, W))) 2).hom := by
  obtain ⟨o, ho, hw⟩ := exists_isDiagramOfSphere_kinkedMirror hK 6
  have hw1 : (kinkedMirror 6).1.writhe o = 1 := by rw [hw]; norm_num
  exact not_surjective_homologyMap_of_sum_finrank_lt ho hw1
    (sum_finrank_homology_cable_kinkedMirror_lt hw1) hW S

/-- No `(-1)`-trace of `J(2, -3)` is diffeomorphic, keeping or reversing orientations, to a trace
of a slice knot. -/
theorem isEmpty_diffeomorph_doubleTwist_slice (hK : Knot.IsDoubleTwist 2 (-3) K)
    (hK' : Knot.IsSlice K') (hW : IsKnotTrace K (-1) W oW) (hW' : IsKnotTrace K' n' W' oW') :
    IsEmpty (W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') := by
  refine ⟨fun Φ => ?_⟩
  have := (isKnotTrace_iff.1 hW').1
  obtain ⟨T', -, ⟨G'⟩⟩ := hW'.exists_traceGluing
  obtain ⟨S, hS⟩ := exists_sphere_surjective_homologyMap G' hK'
  refine not_surjective_homologyMap_doubleTwist hK hW (S.map Φ.symm) ?_
  have h := (AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 Φ.symm.toHomeomorph.toHomotopyEquiv).surjective
  rw [show (⟨(S.map Φ.symm).toFun, (S.map Φ.symm).continuous⟩ : C(OnePoint ℂ, W)) =
      Φ.symm.toHomeomorph.toHomotopyEquiv.toFun.comp ⟨S.toFun, S.continuous⟩ from rfl,
    AlgebraicTopology.singularChainMap_comp, HomologicalComplex.homologyMap_comp]
  exact h.comp hS

/-- **The traces of `J(2, -3)` and `P(3, -3, -8)` are not diffeomorphic**, whatever is asked of
orientations. -/
theorem isEmpty_diffeomorph_doubleTwist_pretzel (hK : Knot.IsDoubleTwist 2 (-3) K)
    (hK' : Knot.IsPretzel [3, -3, -8] K') (hW : IsKnotTrace K (-1) W oW)
    (hW' : IsKnotTrace K' n' W' oW') :
    IsEmpty (W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') :=
  isEmpty_diffeomorph_doubleTwist_slice hK
    (Knot.isSlice_of_isPretzel_three_neg_three_neg_eight hK') hW hW'

end Kirby.ExoticTrace
