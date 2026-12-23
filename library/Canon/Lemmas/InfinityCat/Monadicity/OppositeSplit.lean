/-
Split cosimplicial objects as split simplicial objects of the opposite.
-/
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.SSet.NerveOppositeCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Cosimplicial objects and simplicial objects of the opposite

`N(Δᵒᵖ)` is the opposite of `N(Δ)`, so cosimplicial objects of `C` are simplicial objects of
`Cᵒᵖ`, and the `F`-split ones are the `Fᵒᵖ`-split ones.

## Main definitions and results

* `InfinityCat.opSimplicialObject`
* `InfinityCat.opSimplicialObject_surjective`
* `InfinityCat.isGSplit_opSimplicialObject_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {C D : SSet.{u}}

/-- The opposite category of `Δ` has for nerve the opposite of the nerve of `Δ`. -/
noncomputable abbrev deltaNerveOppositeIso : NDelta.{u} 1 ≅ (nerve (DeltaN.{u} 1)).op :=
  SSet.nerveOppositeIso (DeltaN.{u} 1)

/-- The simplicial object of the opposite that a cosimplicial object is. -/
noncomputable def opSimplicialObject (V : CosimplicialObjectIn C) : SimplicialObjectIn C.op :=
  deltaNerveOppositeIso.hom ≫ opFunctor.map V

/-- Every simplicial object of an opposite comes from a cosimplicial object. -/
theorem opSimplicialObject_surjective :
    Function.Surjective (opSimplicialObject : CosimplicialObjectIn C → _) := by
  intro W
  have : opFunctor.{u}.Full := opEquivalence.full_functor
  obtain ⟨V, hV⟩ := opFunctor.map_surjective (deltaNerveOppositeIso.inv ≫ W)
  exact ⟨V, by rw [opSimplicialObject, hV, Iso.hom_inv_id_assoc]⟩

/-- Reversal of chains commutes with adjoining a least element. -/
theorem nerveMap_addBot_op_reverse :
    nerveMap BotDelta.addBot.{u}.op ≫ (SSet.nerveOppositeIso BotDelta.{u}).hom =
      deltaNerveOppositeIso.hom ≫ opFunctor.map (nerveMap BotDelta.addBot.{u}) :=
  rfl

/-- A cosimplicial object is `F`-split exactly when the simplicial object of the opposite that it
is is `Fᵒᵖ`-split. -/
theorem isGSplit_opSimplicialObject_iff (F : C ⟶ D) (V : CosimplicialObjectIn C) :
    IsGSplit (opFunctor.map F) (opSimplicialObject V) ↔ IsFSplit F V := by
  constructor
  · rintro ⟨W', hW'⟩
    have : opFunctor.{u}.Full := opEquivalence.full_functor
    have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
    obtain ⟨W, hW⟩ := opFunctor.map_surjective ((SSet.nerveOppositeIso BotDelta.{u}).inv ≫ W')
    refine ⟨W, opFunctor.map_injective ((cancel_epi deltaNerveOppositeIso.hom).1 ?_)⟩
    exact (congrArg (deltaNerveOppositeIso.hom ≫ ·) (opFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ opFunctor.map W) nerveMap_addBot_op_reverse.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (nerveMap BotDelta.addBot.{u}.op ≫ ·)
                ((congrArg ((SSet.nerveOppositeIso BotDelta.{u}).hom ≫ ·) hW).trans
                  (Iso.hom_inv_id_assoc _ _))).trans
              (hW'.trans ((Category.assoc _ _ _).trans
                (congrArg (deltaNerveOppositeIso.hom ≫ ·) (opFunctor.map_comp V F).symm)))))))
  · rintro ⟨W, hW⟩
    refine ⟨(SSet.nerveOppositeIso BotDelta.{u}).hom ≫ opFunctor.map W, ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ opFunctor.map W) nerveMap_addBot_op_reverse).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (deltaNerveOppositeIso.hom ≫ ·)
              ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map hW).trans
                (opFunctor.map_comp _ _)))).trans
            (Category.assoc _ _ _).symm)))

end InfinityCat
