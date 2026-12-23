import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Algebraic closures are algebraic

## Main results

* `WebsterWilliamson.isAlgebraic_of_isAlgClosure`
-/

namespace WebsterWilliamson

/-- An algebraic closure of a field is algebraic. Terms with this proof are much shorter than those
with the proof that is found otherwise. -/
instance isAlgebraic_of_isAlgClosure {k F : Type} [Field k] [Field F] [Algebra k F]
    [IsAlgClosure k F] : Algebra.IsAlgebraic k F :=
  IsAlgClosure.isAlgebraic

end WebsterWilliamson
