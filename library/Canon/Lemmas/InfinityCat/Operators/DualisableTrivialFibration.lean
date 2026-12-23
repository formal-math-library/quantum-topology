import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.Operators.Functor

/-!
# Dualisable objects along trivial fibrations

A symmetric monoidal functor that is a trivial fibration has, through every object, a section
that is symmetric monoidal.  So it reflects dualisable objects.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `InfinityCat.Operators.isDualisable_of_rlp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.Operators

/-- A symmetric monoidal functor that is a trivial fibration reflects dualisable objects. -/
theorem isDualisable_of_rlp {C D : SymmetricMonoidalInfinityCategory.{u}}
    {F : C.total ⟶ D.total} (hF : IsSymMonFunctor C.proj D.proj F)
    (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp F)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : IsDualisable D.proj ((underlyingMap F hF.1).app _ x)) : IsDualisable C.proj x := by
  have hm := mono_const_vertex (F.app _ x.1)
  have := hr (SSet.const (F.app _ x.1) : (Δ[0] : SSet.{u}) ⟶ D.total) hm
  have sq : CommSq (SSet.const x.1 : (Δ[0] : SSet.{u}) ⟶ C.total)
      (SSet.const (F.app _ x.1)) F (𝟙 D.total) := ⟨by rw [SSet.const_comp, Category.comp_id]⟩
  have hs : sq.lift ≫ C.proj = D.proj := by
    exact (congrArg (sq.lift ≫ ·) hF.1.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.proj) sq.fac_right).trans (Category.id_comp _)))
  have hsc : IsSymMonFunctor D.proj C.proj sq.lift := by
    refine ⟨hs, fun e he => ?_⟩
    refine (congrArg (IsCoCartesianEdge · (sq.lift.app _ e)) hF.1).mp
      ((isCoCartesianEdge_comp_iff_of_rlp hr D.proj _).2 ?_)
    rw [← NatTrans.comp_app_apply, sq.fac_right]
    exact he
  have h := isDualisable_map (C := D) (D := C) hsc hx
  refine (congrArg (IsDualisable C.proj) (Subtype.ext ?_)).mp h
  have e := congrArg SSet.yonedaEquiv sq.fac_left
  rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
  exact e

end InfinityCat.Operators
