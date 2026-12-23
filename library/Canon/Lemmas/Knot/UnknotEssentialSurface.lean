/-
Boundary circles of the essential surfaces in the exterior of the unknot.
-/
import Canon.Manifold3.EssentialSurface
import Canon.Lemmas.Knot.UnknotBoundaryCircles

/-!
# Essential surfaces in the exterior of the unknot

The boundary circles of the essential surfaces of the exterior of the unknot are longitudes: they
do not turn in the direction of the meridian.  This is
`Knot.SphereTube.degree_snd_eq_zero_of_isBoundaryIncompressible` for an essential surface, which
is boundary-incompressible if it is two-sided and has a boundary-incompressible tubular boundary
if it is one-sided.  So the spanning disc of the unknot, whose boundary is a longitude, has the
only boundary slope that an essential surface of the exterior can have.

## Main statements

* `Knot.SphereTube.degree_snd_eq_zero_of_isEssentialSurface`: a boundary circle of an essential
  surface in the exterior of a zero-framed tube of the great circle has degree `0` in the
  direction of the meridian.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.SphereTube

open Manifold3

/-- **Boundary circles of essential surfaces in the exterior of the unknot are longitudes.**
Let `S` be an essential surface of the exterior of a zero-framed tube `T` of the great circle,
and let `γ` be an injective loop of the torus `Circle × Circle` whose image under the angular
coordinates `(u, w) ↦ T 0 (arg u, w)` of the boundary torus is a component of the boundary of
`S`.  Then the second coordinate of `γ` has degree `0`: the boundary circle does not turn in the
direction of the meridian of the tube. -/
theorem degree_snd_eq_zero_of_isEssentialSurface (T : Tube greatCircle) (hT : T.IsZeroFramed)
    {S : Set ↥T.exterior} (hS : IsEssentialSurface S) (γ : C(Circle, Circle × Circle))
    (hγinj : Function.Injective γ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ Subtype.val '' S ∩ T.boundaryTorus 0)
    (hγC : (range fun u : Circle => T 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
      connectedComponentIn (Subtype.val '' S ∩ T.boundaryTorus 0) x) :
    Circle.degree (ContinuousMap.snd.comp γ) = 0 := by
  obtain ⟨hprop, -, h2s, h1s, -⟩ := hS
  refine degree_snd_eq_zero_of_isBoundaryIncompressible T hT hprop
    (fun h2 => (h2s h2).2) (fun h2 => ?_) γ hγinj hx hγC
  obtain ⟨D, hSD, hDprop, -, hDbinc⟩ := h1s h2
  exact ⟨D, hSD, hDprop, hDbinc⟩

end Knot.SphereTube
