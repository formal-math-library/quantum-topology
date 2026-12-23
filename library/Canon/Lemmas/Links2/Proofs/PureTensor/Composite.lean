import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.Published2.PureTensor

/-!
# The functor of pairs of a composite of central algebras

The tensor category of a composite of two central algebras is a relative tensor product. The proofs
use the functor of pairs `BraidedDualizability.compositeProj`, which is the canonical functor to
this product.
-/

universe u

namespace Published2.Links.PureTensor

open PrTensor

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A B E : BrTensCat k} {C : CentralAlg A B} {D : CentralAlg B E}
  {T : CentralAlg A E}

/-- The functor of pairs of a composite is the canonical functor to the relative tensor product. -/
theorem compositeProj_eq (c : CentralAlg.Composite C D T) :
    BraidedDualizability.compositeProj c =
      Published2.PureTensor.canonicalFunctor (.inr c.isRelativeDeligneKellyProduct) :=
  rfl

end Published2.Links.PureTensor
