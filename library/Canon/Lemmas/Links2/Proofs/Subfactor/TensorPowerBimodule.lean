import Canon.Lemmas.Subfactor.BimodulePowers

/-!
# The tensor powers of an algebra over a subalgebra as objects

The proofs on principal graphs use the tensor powers `M ⊗_N ⋯ ⊗_N M` as objects of the category of
bimodules over two subalgebras `P` and `Q` of `M`.

## Main result

* `Published2.Links.TensorPower.bimod_eq`
-/

open TensorProduct Subfactor

namespace Published2.Links.TensorPower

/-- The object with number `k` of the proofs is the tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1`
factors, with its structure of a bimodule over `P` and `Q`. This holds for every complex algebra
`M`, all subalgebras `N`, `P` and `Q`, and every `k`. -/
theorem bimod_eq {M : Type*} [Ring M] [Algebra ℂ M] (N P Q : Subalgebra ℂ M) (k : ℕ) :
    TensorPowerSucc.bimod N P Q k =
      ModuleCat.of (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (Subfactor.TensorPower N k.succPNat) :=
  rfl

end Published2.Links.TensorPower
