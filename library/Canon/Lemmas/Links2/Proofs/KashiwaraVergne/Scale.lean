import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Derivation
import Canon.Other.Proofs.Lemmas.FiniteType.Series.TangentialDerivation

/-!
# Multiples of tangential derivations

The multiple of a tangential derivation in the proofs is the multiple in the official vector space
`KV.tder`.

## Main results

* `Published2.Links.KashiwaraVergne.tderEquiv_scale`
-/

namespace Published2.Links.KashiwaraVergne

/-- **The multiples of tangential derivations agree**: along the isomorphism of the two spaces of
tangential derivations, over every field, `Canon.TangentialDerivation.scale` is the scalar
multiplication of the official space. -/
theorem tderEquiv_scale {K : Type*} [Field K] {n : ℕ} (c : K)
    (u : Canon.TangentialDerivation K n) : tderEquiv (u.scale c) = c • tderEquiv u :=
  rfl

end Published2.Links.KashiwaraVergne
