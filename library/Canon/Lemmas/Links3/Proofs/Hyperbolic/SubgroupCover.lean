import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Subcover
import Canon.Published3.Hyperbolic.CoverStructure

/-!
# Coverings of complete hyperbolic 3-manifolds

The covering of a complete hyperbolic 3-manifold by a subgroup of its group is the same in the study
of virtual properties and in `Published3.hyperbolicCover`.

## Main result

* `Published3.Links.SubgroupCover.restrict_eq`.
-/

namespace Published3.Links.SubgroupCover

open Hyperbolic

/-- **Hyperbolic coverings.** The two complete hyperbolic structures on the orbit space of a
subgroup of the group of a complete hyperbolic structure are equal. -/
theorem restrict_eq {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    {Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΔ : Δ ≤ S.Γ) :
    S.restrict hΔ = hyperbolicCover S Δ hΔ :=
  rfl

end Published3.Links.SubgroupCover
