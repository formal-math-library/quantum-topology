/-
The one-click rotation of a λ-lattice.
-/
import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Published2.LambdaLattice.Click

/-!
# The one-click rotation of a λ-lattice

Officially the rotation by one string is a linear isomorphism of `A (i + 1) (i + k + 1)` onto
`A i (i + k)`, scaled so that it preserves the trace norm.  The proofs have it as a linear map of the
ambient algebra with another scaling.

## Main results

* `Published2.Links.SmallIndexSubfactors.coe_click`: its values are the official ones up to a power of
  the modulus.
-/

namespace Published2.Links.SmallIndexSubfactors

/-- The click of the proofs is the official rotation by one string, up to the scale: on the elements of
`A (i + 1) (i + k + 1)`, with `k ≥ 1`, the official one is `d ^ (k - 1)` times that of the proofs, where
`d` is the modulus of the λ-lattice. -/
theorem coe_click {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : LambdaLattice 𝔄) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) (y : L.alg (i + 1) (i + k + 1)) :
    (LambdaLattice.click L i hk y : 𝔄) =
      (L.modulus : ℂ) ^ (k - 1) • SmallIndexSubfactors.click L i k y := by
  rw [SmallIndexSubfactors.click_apply, smul_smul, ← pow_add, show k - 1 + 2 = k + 1 by omega]
  rfl

end Published2.Links.SmallIndexSubfactors
