import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Existence of values of a right adjoint

A functor out of a presentable infinity-category that preserves small colimits has a value of a
right adjoint at every object of a locally small target.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A functor that preserves small colimits from a presentable infinity-category to one with
small mapping spaces has values of a right adjoint at all objects (Lurie, *Higher topos theory*,
5.5.2.9). -/
theorem exists_isRightAdjointValueAt {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (hC : IsPresentable.{w} C) (hD : HasSmallFillers.{w} D) {F : C ⟶ D}
    (hF : PreservesSmallColimits.{w} F) (d : D _⦋0⦌) :
    ∃ c : C _⦋0⦌, IsRightAdjointValueAt F d c := by
  obtain ⟨v, hv⟩ := exists_isStronglyFinal_overObjects hC hD F
    ((preservesSmallColimits_iff F).1 hF) d
  have := quasicategory_overObjects F d
  exact ⟨_, v, (isStronglyFinal_iff_isHomTerminal v).1 hv, rfl⟩

end InfinityCat
