import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.PrTensor.RegularAlgebra

/-!
# The central functor of a braided tensor category

The proofs on the duality between a braided tensor category `A` and its braiding reverse use the
monoidal functor `BraidedDualizability.BrDual.regularPair A`, which sends the pair `(a, b)` to
`a ⊗ b` in the centre of `A`, with the braiding for `a` and the inverse braiding for `b`. It is the
central functor of the official regular central algebra `PrTensor.CentralAlg.regular A`.

## Main statements

* `Published2.Links.RegularPair.regularPair_eq`
* `Published2.Links.RegularPair.regularPairMonoidal_eq`
-/

open CategoryTheory PrTensor BraidedDualizability

universe u

namespace Published2.Links.RegularPair

variable {k : Type u} [Field k]

/-- **The central functor.** For every braided tensor category `A` the functor `regularPair A` of
the proofs is the functor of the official regular central algebra of `A`. -/
theorem regularPair_eq (A : BrTensCat k) : BrDual.regularPair A = (CentralAlg.regular A).functor :=
  rfl

/-- **The monoidal structure of the central functor.** For every braided tensor category `A` the
monoidal structure of `regularPair A` in the proofs is that of the functor of the official regular
central algebra of `A`. -/
theorem regularPairMonoidal_eq (A : BrTensCat k) :
    BrDual.regularPairMonoidal A = (CentralAlg.regular A).monoidal :=
  rfl

end Published2.Links.RegularPair
