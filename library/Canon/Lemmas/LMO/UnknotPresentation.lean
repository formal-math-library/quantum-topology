import Canon.Lemmas.LMO.UnknotSeries
import Canon.Lemmas.Manifold3.LensSurgery

/-!
# The unknot of framing four presents a lens space

Surgery on the great circle with framing four, read on the hump through the isotopy between the
two, gives `L(4, 1)` with reversed orientation.

## Main results

* `LMO.isSurgery_unknot_four_lens_neg`: the presentation of `-L(4, 1)`.
-/

open scoped Manifold
open Metric

noncomputable section

namespace LMO

open Manifold3 in
attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere in
/-- Surgery on the unknot with framing `4` gives the lens space `L(4, 1)` with the orientation
opposite to the one that comes from the 3-sphere. -/
theorem isSurgery_unknot_four_lens_neg :
    Kirby.IsSurgery (omega.unknot 4).toSphere (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  refine Kirby.IsSurgery.of_isotopicB ?_ (greatCircle_isotopicB_unknot 4)
  have hs := UnknotSurgery.isOrientedDehnSurgery_tube_neg LensSurgery.isOrientedDehnSurgery_lens
  obtain ⟨h, g, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hs
  refine ⟨inferInstance, _, fun i => ?_, h, g, h1, h2, h3⟩
  refine (Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hs.2.1 _ i).trans ?_
  rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  norm_num

end LMO

end
