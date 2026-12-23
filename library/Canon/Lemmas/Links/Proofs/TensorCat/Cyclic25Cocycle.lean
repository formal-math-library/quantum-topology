import Canon.Lemmas.TensorCat.VecG.Cyclic
import Canon.Published.PointedBraided.CyclicCocycle

/-!
# The cyclic modular category of order 25

The abelian 3-cocycle `TensorCat.VecG.cyclic25Cocycle` on the cyclic group of order `25` is the
abelian 3-cocycle `Published.PointedBraided.cyclicCocycle` of the cyclic modular categories for the
primitive root of unity `exp(2πi/25)`.

## Main results

* `Published.Links.Cyclic25Cocycle.cyclic25Cocycle_eq`: the two abelian 3-cocycles are equal.
-/

namespace Published.Links.Cyclic25Cocycle

open TensorCat.VecG Published.PointedBraided

/-- **The cyclic modular category of order 25.** The abelian 3-cocycle
`TensorCat.VecG.cyclic25Cocycle` is `Published.PointedBraided.cyclicCocycle` on the cyclic group of
order `25`, for the root of unity `exp(2πi/25)`. -/
theorem cyclic25Cocycle_eq : cyclic25Cocycle = cyclicCocycle 25 zeta25 zeta25_pow := by
  refine Subtype.ext (Prod.ext (funext₃ fun a b c => cyclic25Cocycle_assoc a b c)
    (funext₂ fun a b => ?_))
  exact (pow_eq_pow_mod _ zeta25_pow).trans (congrArg (zeta25 ^ ·) (ZMod.val_mul _ _).symm)

end Published.Links.Cyclic25Cocycle
