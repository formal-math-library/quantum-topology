import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Published3.Category.PairFunctor

/-!
# The canonical functor from two copies of a braided category to the centre

`Canon.DrinfeldCenter.quantumDoubleFunctor C` is the functor
`Published3.DrinfeldCenter.pairFunctor C` with its structure of a monoidal functor.
-/

universe v u

open CategoryTheory

namespace Published3.Links.CenterPairFunctor

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two canonical functors to the Drinfeld centre are the same monoidal functor. -/
theorem quantumDoubleFunctor_eq :
    Canon.DrinfeldCenter.quantumDoubleFunctor C =
      LaxMonoidalFunctor.of (DrinfeldCenter.pairFunctor C) :=
  rfl

end Published3.Links.CenterPairFunctor
