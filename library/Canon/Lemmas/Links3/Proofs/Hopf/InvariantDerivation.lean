import Canon.Lemmas.RingTheory.InfinitesimalTranslation
import Canon.Published3.Hopf.InvariantDerivation

/-!
# Infinitesimal translations of an affine group

Some proofs give a tangent vector at the unit of an affine group as a functional on a space `V` with
a map `π` from the coordinate ring that satisfies the Leibniz rule at the unit, such as the
cotangent space. Its infinitesimal translation is the official invariant derivation.

## Main result

* `Published3.Links.InvariantDerivation.translation_eq_invariantDerivation`
-/

namespace Published3.Links.InvariantDerivation

open Bialgebra HopfAlgebra InfinitesimalTranslation

variable {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

/-- The law of the counit. -/
theorem contractRight_comul (f : H) : InfinitesimalTranslation.contractRight
    (counitAlgHom k H).toLinearMap (comulAlgHom k H f) = f := by
  simp [InfinitesimalTranslation.contractRight]

/-- **Infinitesimal translations** are the official invariant derivations: the functional `v` of `V`
gives the tangent vector `v ∘ π` at the unit. -/
theorem translation_eq_invariantDerivation {π : H →ₗ[k] V}
    (hπ : ∀ f g, π (f * g) = counitAlgHom k H f • π g + counitAlgHom k H g • π f) (v : V →ₗ[k] k) :
    translation (comulAlgHom k H) hπ contractRight_comul v =
      invariantDerivation k H (.mk (v ∘ₗ π) fun f g => by simp [hπ, mul_comm]) :=
  rfl

end Published3.Links.InvariantDerivation
