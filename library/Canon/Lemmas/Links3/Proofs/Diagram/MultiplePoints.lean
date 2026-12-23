import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionPicture
import Canon.Published2.LinkProjection.Crossings

/-!
# Points over the crossings of a projection

The proofs about pictures of tangles take the points of a set in space over which or under which
another point of the set lies. These are the points of the set over the official crossing points of
the vertical projection, so that each of the two sets determines the other one.

## Main results

* `Published3.Links.branchPoints_eq`: the points over the crossing points.
* `Published3.Links.image_branchPoints`: the crossing points are the images of these points.
-/

namespace Published3.Links

open Published2.LinkProjection

variable (K : Set (EuclideanSpace ℝ (Fin 3)))

/-- The points of a set in space that share their first two coordinates with another point of the
set are its points over the crossing points of the projection to these coordinates. -/
theorem branchPoints_eq :
    Canon.branchPoints K = K ∩ (fun p => (p 0, p 1)) ⁻¹' crossings (fun p => (p 0, p 1)) K := by
  ext p
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · rintro ⟨q, hq, hne, h0, h1⟩
    exact ⟨q, hq, p, hp, hne, Prod.ext h0 h1, rfl⟩
  · rintro ⟨a, ha, b, hb, hne, h, h'⟩
    by_cases hap : a = p
    · subst hap
      exact ⟨b, hb, hne.symm, congrArg Prod.fst h', congrArg Prod.snd h'⟩
    · exact ⟨a, ha, hap, congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The crossing points are the images of these points. -/
theorem image_branchPoints :
    (fun p => (p 0, p 1)) '' Canon.branchPoints K = crossings (fun p => (p 0, p 1)) K := by
  rw [branchPoints_eq, Set.image_inter_preimage, Set.inter_eq_right]
  rintro _ ⟨a, ha, -, -, -, rfl, -⟩
  exact ⟨a, ha, rfl⟩

end Published3.Links
