/-
The theory of powers of the unit of a preordered commutative monoid.
-/
import Canon.Lemmas.HigherCat.LaxArrowValue
import Canon.Lemmas.HigherCat.UnitCell

/-!
# The powers of `1`

In the symmetric monoidal category of a preordered commutative monoid the theory of the powers
of `1` is constant at the unit, whichever object of the value at `⟨0⟩` gives the unit.

## Main results

* `HigherCat.orderedGamma.powTrans_one_eq_unitTransFrom`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The powers of `1` are constant at the unit. -/
theorem orderedGamma.powTrans_one_eq_unitTransFrom {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (Z : A ⟶ (gammaConst 1).obj (AddCommMonCat.of (ULift.{u} ℕ)))
    (u : ((orderedGamma M).obj (0 : ℕ)).Obj) :
    Z ≫ orderedGamma.powTrans (1 : M) = unitTransFrom A (orderedGamma M) u := by
  ext m K L x
  refine OrderHom.ext _ _ (funext fun i => MonoidChain.ext_steps fun t => ?_)
  refine (MonoidChain.ofTuple_step _ t).trans ((one_pow _).trans ?_)
  exact ((MonoidChain.push_step _ _ t).trans (Finset.prod_eq_one fun j => j.elim0)).symm

end HigherCat
