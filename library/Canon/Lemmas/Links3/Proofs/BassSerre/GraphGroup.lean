import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Action
import Canon.Lemmas.Links3.Proofs.GroupTheory.GraphGroups

/-!
# The generators of the group of a graph of groups

The isomorphism from the group of a graph of groups in the proofs to the official fundamental group
carries the homomorphisms from the vertex groups to the official ones, and each dart to the letter
of the edge in this direction.

## Main results

* `Published3.Links.GraphGroups.groupEquiv_vert`: the elements of the vertex groups.
* `Published3.Links.GraphGroups.groupEquiv_dart`: the darts.
-/

namespace Published3.Links.GraphGroups

open LowDimensionalTopology Published3.BassSerre

variable {K : Type} [Group K] {V D : Type} {Γ : GraphGroup K V D} {O : Set D}
  (hO : IsOrientation Γ O)

/-- **The vertex groups.** Their homomorphisms to the two fundamental groups agree. -/
theorem groupEquiv_vert (v : V) (g : Γ.grp v) :
    groupEquiv hO (Γ.vert v g) = ofVertex (Γ := graph hO) (tree Γ O) v g :=
  toFundamentalGroup_inl hO v g

/-- **The letters.** A dart is the letter of its edge, run in the direction of the dart. -/
theorem groupEquiv_dart (x : O × Bool) :
    groupEquiv hO (Γ.dart (dart Γ x)) = stableLetter (Γ := graph hO) (tree Γ O) x :=
  (toFundamentalGroup_inr hO _).trans (congrArg _ ((dartEquiv hO).symm_apply_apply x))

end Published3.Links.GraphGroups
