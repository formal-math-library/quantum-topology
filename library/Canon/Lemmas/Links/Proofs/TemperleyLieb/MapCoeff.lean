import Canon.Lemmas.TemperleyLieb.GenericClassification
import Canon.Published.TemperleyLieb.ChangeOfRing

/-!
# Change of coefficients in the Temperley–Lieb algebras

The two homomorphisms induced on the Temperley–Lieb algebras by a change of the ring of
coefficients are the same.
-/

namespace Published.Links.MapCoeff

/-- For a homomorphism `φ` of rings with `φ δ = τ`, the homomorphism `TemperleyLiebB.TL.mapCoeff` of
the Temperley–Lieb algebras is `Published.TemperleyLieb.mapCoefficients`. -/
theorem mapCoeff_eq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (δ : R) (n : ℕ) {τ : S}
    (hτ : φ δ = τ) :
    TemperleyLiebB.TL.mapCoeff φ δ n hτ = Published.TemperleyLieb.mapCoefficients φ hτ n :=
  rfl

end Published.Links.MapCoeff
