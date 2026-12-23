import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# The value at an object of the functor given by a natural transformation

## Main results

* `HigherCat.symmMonoidalFun.evalObj_app_ofNatTrans`: the symmetric monoidal functor given by a
  natural transformation `F` takes at an object `p` the value `F p`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

/-- The symmetric monoidal functor given by a natural transformation `F` takes at an object `p`
of the source the value `F p`. -/
theorem symmMonoidalFun.evalObj_app_ofNatTrans {n : ℕ}
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) p := by
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

end HigherCat
