import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects

/-!
# The values of a right adjoint

A right adjoint of a functor of quasicategories gives at every object a value of a right adjoint.

## Main results

* `LanglandsTheory.RankOne.isRightAdjointValueAt_of_adjunction`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace LanglandsTheory.RankOne

/-- A right adjoint gives the values of a right adjoint at every object. -/
theorem isRightAdjointValueAt_of_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    IsRightAdjointValueAt F.hom d (G.hom.app _ d) := by
  have := C.property
  have := D.property
  have := quasicategory_overObjects F.hom d
  refine ⟨adj.counitObject d,
    (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject d), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans
      (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]))

end LanglandsTheory.RankOne
