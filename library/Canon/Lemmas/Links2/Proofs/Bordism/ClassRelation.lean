/-
The relation of a morphism of the oriented bordism category, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Lemmas.Links2.Proofs.Bordism.Lagrangian
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationLagrangian
import Canon.Published2.Bordism.ClassRelation

/-!
# The relation of a morphism of the bordism category

A morphism of the category of surfaces and bordisms relates the first real cohomologies of its ends.
The relation of `Canon.Bord.boundaryRelation` is the official one, for all morphisms.

## Main results

* `Published2.Links.Bordism.map_boundaryRelation_officialHom`
-/

open AlgebraicTopology CategoryTheory
open Canon (Bord)

noncomputable section

namespace Published2.Links.Bordism

/-- **The relation of a morphism.**  For a morphism of the category of surfaces and bordisms, the
relation of `Canon.Bord.boundaryRelation` between the first real cohomologies of its two ends is the
official relation of the same morphism. -/
theorem map_boundaryRelation_officialHom {X Y : Bord 2} (f : X ⟶ Y) :
    (Published2.Bordism.boundaryRelation (officialHom f)).map
        ((otherRealCohomologyEquiv X.manifold.carrier).prodCongr
          (otherRealCohomologyEquiv Y.manifold.carrier)).toLinearMap =
      Bord.boundaryRelation f := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  exact map_boundaryRelation W

end Published2.Links.Bordism

end
