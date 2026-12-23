/-
The cohomology classes of a part of a surface, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.InteriorCohomology
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordism

/-!
# The classes of a surface that are supported in a part of it

Both parts of the library take, among the classes of a surface that vanish on the boundary, those that vanish
also off a given set. The natural isomorphism of the two first real cohomologies carries the one
subspace to the other.

## Main statement

* `Published2.Links.Bordism.map_supportedClasses`
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.Bordism

/-- **The classes supported in a set agree.** For every bordism between closed curves and every set
`A` the natural isomorphism of the two first real cohomologies carries the official classes
supported in `A` onto those of the proofs. -/
theorem map_supportedClasses {X Y : Canon.ClosedOrientedManifold 1} (W : Canon.Bordism X Y)
    (A : Set W.carrier) :
    (Published2.Bordism.supportedClasses (official W) 1 A).map
        (otherRealCohomologyEquiv W.carrier).toLinearMap =
      (W.supportedClasses A).map W.interiorCohomology.subtype := by
  refine (Submodule.map_inf _ (otherRealCohomologyEquiv W.carrier).injective).trans ?_
  rw [Canon.Bordism.supportedClasses, Submodule.map_comap_subtype]
  exact congrArg₂ (· ⊓ ·) (map_interiorCohomology W) (map_ker_map _)

end Published2.Links.Bordism
