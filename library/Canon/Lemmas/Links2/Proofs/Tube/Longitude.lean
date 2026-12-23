/-
The longitude of an oriented tube is the official one.
-/
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Published2.TubeLongitude

/-!
# The longitude of an oriented tube

An oriented tube of the proofs is an open embedding `τ` of `S¹ × ℂ`.  The closed solid torus inside
is an official tube of the same knot, and both have the same longitude `z ↦ τ (z, 1)`.

## Main results

* `Published2.Links.Tube.isTube_of_isOrientedTube`: the official tube inside an oriented tube.
* `Published2.Links.Tube.longitude_eq`: the two longitudes agree.
-/

open Set Metric
open scoped Manifold ContDiff

namespace Published2.Links.Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Canon.ManifoldOrientation I M} {K : Set M} {τ : Circle × ℂ → M}

/-- The closed solid torus inside an oriented tube of a knot, in the sense of the proofs, is an
official tube of that knot. -/
theorem isTube_of_isOrientedTube (hτ : Canon.IsOrientedTube o K τ) :
    Knot.IsTube K fun p : Circle × closedBall (0 : ℂ) 1 => τ (p.1, (p.2 : ℂ)) := by
  have h := Knot.isTube_of_isTube (τ := fun p : Canon.SolidTorus => τ (p.1, (p.2 : ℂ)))
    ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩
  rwa [show Canon.tubeCore (fun p : Canon.SolidTorus => τ (p.1, (p.2 : ℂ))) = K from
    hτ.range_core] at h

/-- **The longitude of a tube.**  For every oriented tube of a knot the longitude that the proofs
use, a closed curve in the complement of the knot, is the official one. -/
theorem longitude_eq (hτ : Canon.IsOrientedTube o K τ) :
    hτ.longitude = TubeLongitude.longitude (isTube_of_isOrientedTube hτ) :=
  rfl

end Published2.Links.Tube
