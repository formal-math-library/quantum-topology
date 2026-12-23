import Canon.Lemmas.Links3.Analysis.InteriorDirections
import Canon.Other.Proofs.Lemmas.Analysis.ConvexEntry

/-!
# Inward directions of convex sets

For a convex set and a point of its closure, `Canon.inwardDirections` is the cone
`Published3.interiorDirections` of interior directions.
-/

namespace Published3.Links

/-- The inward directions of a convex set at a point of its closure are its interior directions. -/
theorem inwardDirections_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
    (hR : Convex ℝ R) {p : E} (hp : p ∈ closure R) :
    Canon.inwardDirections R p = interiorDirections R p :=
  Set.ext fun _ => (mem_interiorDirections_iff hR hp).symm

end Published3.Links
