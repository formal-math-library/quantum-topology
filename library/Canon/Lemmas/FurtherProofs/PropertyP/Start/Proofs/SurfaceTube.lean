/-
The tube of a surface exterior as a tube of a knot.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.KnotFloer.Proofs.Fibred.TurningField

/-!
# The tube at the exterior of a surface

## Main results

* `FurtherProofs.PropertyP.exists_tube_of_isSurfaceExterior`: it is a zero-framed tube of a knot.
-/

open Canon Canon.Sutured
open scoped Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The tube of a surface exterior**, with its angle unrolled, is a zero-framed orientation
preserving tube of a knot with the same points. -/
theorem exists_tube_of_isSurfaceExterior {k : Canon.Knot} {F : SeifertSurface k.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) :
    ∃ (L : Knot.Link (𝓡 3) SphereThree 1) (T : Knot.Tube L), L.carrier = k.1.sphereImage ∧
      (∀ t w, T 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) ∧ T.IsZeroFramed ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) := by
  have hS := hX.isSeifertFramedTube
  rw [← Manifold.toOther_sphereOrientation] at hS
  obtain ⟨hτ, hn⟩ := hS
  have ho : hτ.tube.PreservesOrientation (Manifold.sphereOrientation 3) :=
    hτ.preservesOrientation_tube
  refine ⟨hτ.link, hτ.tube, hτ.carrier_link, fun t w => rfl, ?_, ho⟩
  refine (hτ.tube.isZeroFramed_iff_isSeifertFramedTube ho).2 fun i => ?_
  rw [hτ.circleTube_tube, hτ.range_link]
  exact ⟨hτ, hn⟩

end FurtherProofs.PropertyP

end
