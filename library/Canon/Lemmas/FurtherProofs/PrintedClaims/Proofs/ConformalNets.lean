/-
Framed field theories of finite conformal nets, for the 3-category of conformal nets itself.
-/
import Canon.Lemmas.FurtherProofs.PrintedClaims.ConformalNets
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs

/-!
# Framed field theories of finite conformal nets

The theorem of Bartels, Douglas and Henriques on framed field theories for the symmetric monoidal
3-category of finite conformal nets with all its cells.

## Main results

* `FurtherProofs.ConformalNets.exists_framedFieldTheory`.
-/

namespace FurtherProofs.ConformalNets

open CategoryTheory Simplicial Opposite HigherCat HigherBord StatementNotions FieldTheoryResults.ConformalNets

/-- **Framed field theories of finite conformal nets** (Bartels, Douglas and Henriques). Let CN be
the symmetric monoidal 3-category of finite conformal nets, and suppose that the framed cobordism
hypothesis applies to it: there are a symmetric monoidal complete 3-fold Segal space `T` and an
equivalence `E` from its tricategory to CN that is monoidal on homotopy 2-categories. Then every
finite conformal net `A` is, up to equivalence, the value at the point of a symmetric monoidal
functor from the 3-framed bordisms to `T`, and any two such functors are equivalent. -/
theorem exists_framedFieldTheory (C : LawfulChoices)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) C.dicategory.tricategory}
    (hE : E.IsTriequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1)
      (HomotopyTwoCategory.delooping C.dicategory) E.homotopyPseudofunctor)
    (A : FiniteNet) :
    (∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) T).Obj,
        AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z)) A) ∧
      ∀ Z Z' : (symmMonoidalFun (PBordFrGamma 3 3) T).Obj,
        AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z)) A →
          AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z')) A →
            SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) T).core) Z =
              SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) T).core) Z' :=
  exists_framedFieldTheory_proved C.hasNetTensorCells C.isNetsDicategory hT hE hM A A HEq.rfl

end FurtherProofs.ConformalNets
