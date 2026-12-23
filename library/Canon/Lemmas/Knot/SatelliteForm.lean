/-
Satellite knots from embedded solid tori.
-/
import Canon.Knot.Satellite
import Canon.Lemmas.Knot.TameOfTube

/-!
# Satellite knots from embedded solid tori

In the `3`-sphere an embedded solid torus is a tubular neighbourhood of its core and carries a
tame knot of the solid torus to a tame knot, by invariance of domain.  So the two clauses of
`Knot.IsSatellite` on the tube and on the tameness of the satellite are automatic.

## Main results

* `Knot.isSatellite_iff_exists_isEmbedding`: a satellite knot is the image of a pattern under an
  embedded solid torus with knotted core.
-/

open Topology

namespace Knot

/-- A set is a satellite knot exactly when it is the image of a pattern under an embedding of the
solid torus in the sphere whose core circle goes to a non-trivial knot. -/
theorem isSatellite_iff_exists_isEmbedding
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsSatellite K ↔
      ∃ (e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (P : Set (Circle × Metric.closedBall (0 : ℂ) 1)),
        IsEmbedding e ∧ IsKnotted (e '' {p | (p.2 : ℂ) = 0}) ∧ IsPattern P ∧ K = e '' P := by
  constructor
  · rintro ⟨e, P, he, hc, hP, -, hK⟩
    exact ⟨e, P, he.1, hc, hP, hK⟩
  · rintro ⟨e, P, he, hc, hP, hK⟩
    refine ⟨e, P, ⟨he, rfl,
      range_mem_nhdsSet_image_core_of_chartedSpace he.continuous he.injective⟩, hc, hP, ?_, hK⟩
    obtain ⟨ν, hν, hν', -⟩ := hP.1
    exact IsTame.of_isEmbedding (he.comp hν) (by rw [Set.image_comp, hν'])

end Knot
