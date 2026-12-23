/-
The inner products on the bimodules of sectors and of amplified endomorphisms.
-/
import Canon.Lemmas.Links2.Proofs.Sector.AmplifiedEnd
import Canon.Lemmas.Sector.Star
import Canon.Published2.Sector.InnerProduct

/-!
# The inner product on the bimodule of a star sector

A sector of an algebra with an involution is a star sector if its homomorphism to matrices respects
the involutions.  That is the condition on an amplified endomorphism under which its bimodule has
the official inner product, and the inner product of the proofs is the same.

## Main result

* `Published2.Links.Sector.innerProduct_equiv`
-/

namespace Published2.Links.Sector

/-- **The inner product on the bimodule of a star sector** is the official one on the bimodule of
the amplified endomorphism, for every complex algebra with an involution and every star sector. -/
theorem innerProduct_equiv {N : Type*} [Ring N] [Algebra ℂ N] [StarRing N]
    (X : Subfactor.Sect ℂ N) (hX : X.IsStar) : (equiv ℂ N X).innerProduct hX = X.form hX :=
  rfl

end Published2.Links.Sector
