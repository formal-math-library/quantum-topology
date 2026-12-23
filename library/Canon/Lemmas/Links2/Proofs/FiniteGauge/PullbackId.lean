import Canon.Lemmas.FiniteGauge.RelativeBundle
import Canon.Published2.FiniteGauge.PullbackId

/-!
# Pulling principal bundles back along the identity map

The isomorphism `FiniteGauge.PrincipalBundleB.pullbackIdIso` of the proofs, from pulling back along
the identity map to the identity functor, is the official one.

## Main result

* `pullbackIdIso_eq`: the two natural isomorphisms are equal.
-/

universe u v

namespace Published2.Links.FiniteGauge

/-- **The natural isomorphism of the proofs is the official one**, for every group and base. -/
theorem pullbackIdIso_eq (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] :
    _root_.FiniteGauge.PrincipalBundleB.pullbackIdIso Γ X =
      Published2.FiniteGauge.pullbackIdIso Γ X :=
  CategoryTheory.Iso.ext rfl

end Published2.Links.FiniteGauge
