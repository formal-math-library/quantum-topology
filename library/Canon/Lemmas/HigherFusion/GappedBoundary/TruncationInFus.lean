import Canon.HigherFusion.GappedBoundary.TruncationInCatC
import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherFusion.GappedBoundary.TruncationValues

/-!
# The values of the truncation of a theory with values in `Fus`

The truncation to dimensions one to three of a theory `T` with values in `Fus` has at every bordism
the value of `T`, read in `Cat_ℂ`.  Another identification of the endomorphisms of the unit of `Fus`
with the finite semisimple categories changes it by an equivalence.

## Main results

* `HigherFusion.exists_evalAt_truncationIn`
* `HigherFusion.exists_span_truncationIn`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CobordismLurie HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

open Supplements FurtherNotions

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj}

/-- **The truncation has the values of the theory.**  At every bordism `p` of dimensions one to
three the truncation of `T` is the image in `Cat_ℂ` of an endomorphism `z` of the unit of `Fus`,
and this `z` is the value of `T` at `p`, up to a path. -/
theorem exists_evalAt_truncationIn (J : FullyFaithfulLoopMap T) (k : Fin 2 → SimplexCategory)
    (p : ((framedBordLoop.{1}.obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    ∃ z : (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).obj (op k)) _⦋0⦌,
      (symmMonoidalFun.evalAt J.target (op k) p).app (op ⦋0⦌) (truncationIn T J) =
          ((J.toCatC.app (1 : ℕ)).app (op k)).app (op ⦋0⦌) z ∧
        SSet.π₀.mk ((iteratedLooping.toCell 1 _ _ k).app (op ⦋0⦌) z) =
          SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit (liftGamma.{1} E.model)).app
            (1 : ℕ)).app (op (loopIndex 1 k))).app (op ⦋0⦌) (ULift.up
              ((symmMonoidalFun.evalAt E.model (op (loopIndex 1 k)) (ULift.down
                ((iteratedLooping.toCell 1 _ _ k).app (op ⦋0⦌) p))).app (op ⦋0⦌) T))) :=
  ⟨_, symmMonoidalFun.evalAt_postcompObj _ J.toCatC (liftedTruncation T) (op k) p,
    π₀_mk_toCell_truncation emptyBordBase (liftedTheory T) k p⟩

/-- **The identification of the endomorphisms of the unit does not matter**: for two of them the
truncations of `T` correspond under an equivalence of the two 2-categories of finite semisimple
categories. -/
theorem exists_span_truncationIn (J J' : FullyFaithfulLoopMap T) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2) (p : StrictEquivalence B (fsCat J.catC))
      (q : StrictEquivalence B (fsCat J'.catC)) (Z : SymmMonoidalFunctor framedBordLoop.{1} B),
      truncationIn T J =
          (symmMonoidalFun.postcomp framedBordLoop.{1} (p.1 ≫ fsCat.ι J.catC)).app (op ⦋0⦌) Z ∧
        truncationIn T J' =
          (symmMonoidalFun.postcomp framedBordLoop.{1} (q.1 ≫ fsCat.ι J'.catC)).app (op ⦋0⦌) Z :=
  ⟨_, J.toFSCat, J'.toFSCat, liftedTruncation T, rfl, rfl⟩

end HigherFusion

end
