import Canon.Lemmas.FusionFieldTheory.Dualizable.ReadingPureTensors
import Canon.Published2.PureTensor

/-!
# Pure tensors in composites of bimodule categories

The composite of two bimodule categories over finite tensor categories is their relative tensor
product. The proofs write `m ⊠ n` for its objects `FusionFieldTheory.Dualizable.pureTensor`; these
are the official pure tensors.

## Main result

* `Published2.Links.DeligneProduct.pureTensor_eq`: the two objects agree.
-/

open TensorCat TensorCat.FinBimodCat

namespace Published2.Links.DeligneProduct

universe w

variable {k : Type w} [Field k] {A C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A C}
  {N : FinBimodCat k C D} {P : FinBimodCat k A D}

/-- The **pure tensor** of the proofs in a composite is the official one in the relative tensor
product that the composite is. -/
theorem pureTensor_eq (c : Composite M N P) (m : M.carrier) (n : N.carrier) :
    FusionFieldTheory.Dualizable.pureTensor c m n =
      Published2.PureTensor.pureTensor (.inl c.isRelativeDeligneProduct) m n :=
  rfl

end Published2.Links.DeligneProduct
