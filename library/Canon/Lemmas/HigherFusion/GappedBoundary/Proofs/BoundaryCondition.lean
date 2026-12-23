import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryValue

/-!
# The boundary condition of a boundary theory

The value at the point of a boundary theory of a 3-dimensional framed theory `F` is a 1-morphism
from the unit to the value of `F` at the point.

## Main results

* `HigherFusion.exists_isBoundaryValue_iff`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- **A boundary theory of `F` gives a 1-morphism from the unit to `F(+)`.**  In a complete target a
boundary theory `Zb` of the framed theory `F` has as its value at the point a 1-morphism `f` from a
unit to an object equivalent to the value of `F` at the point, and its values at the point are the
arrows that are equivalent to `f`. -/
theorem exists_isBoundaryValue_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj}
    {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj} (hZb : IsFramedBoundaryTheory Zb F) :
    ∃ (a b : (C.obj (1 : ℕ)).Obj) (f : ((C.obj (1 : ℕ)).homSpace a b).Obj), IsUnitObj C a ∧
      IsEquivalentObj (C.obj (1 : ℕ)) b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
      ∀ {x y : (C.obj (1 : ℕ)).Obj} (g : ((C.obj (1 : ℕ)).homSpace x y).Obj),
        IsBoundaryValue Zb g ↔ IsEquivalentObj ((curry (C.obj (1 : ℕ))).obj (op ⦋1⦌))
          (objMap (homSpaceArrow _ a b) f) (objMap (homSpaceArrow _ x y) g) := by
  let v := (symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb
  let w := (evalHalfInterval 2 C).app (op ⦋0⦌) Zb
  have hw : (unitSourceArrows.arrow (n := 2) C).app (op ⦋0⦌) w = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitSourceEval_fst C (halfInterval 2)
      (halfIntervalEmptyEnd 2) (sourceMap_halfInterval 2)) (op ⦋0⦌)) Zb
  obtain ⟨f, hf⟩ := exists_homSpaceArrow_eq_of_ends (C.obj (1 : ℕ)) v (sourceHom 2)
    (HalfInterval.targetHom 2) rfl rfl
  refine ⟨_, _, f, ⟨hC.1, ?_⟩, ?_, fun g => by rw [hf]; rfl⟩
  · obtain ⟨c, -⟩ := (hC.1.isWeakEquivalence_toUnit_obj_zero
      (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk (X := 𝟙_ SSet.{0}) PUnit.unit)
    obtain ⟨e, rfl⟩ := c.mk_surjective
    refine ⟨e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_⟩
    have h₁ := π₀_mk_app_fst_eq (sourceMap (C.obj (1 : ℕ))) _ w
    have h₂ := π₀_mk_app_fst_eq (unitMap C) (𝟙 (C.obj (1 : ℕ)).core)
      ((CategoryTheory.ConcreteCategory.hom ((hoPullback.snd _ _).app (op ⦋0⦌))) w)
    exact (congrArg (SSet.mapπ₀ (unitMap C)) (π₀_mk_obj_zero_eq hC.1 _ _)).trans
      ((h₂.trans h₁.symm).trans
        (congrArg (fun x => SSet.π₀.mk ((sourceMap (C.obj (1 : ℕ))).app (op ⦋0⦌) x)) hw))
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_
    exact (congrArg SSet.π₀.mk (congrArg _ hw.symm)).trans
      ((π₀_evalPoint_precomp_inclusion Zb).symm.trans (π₀_evalPoint_eq_of_isEquivalentObj hC hZb))

end HigherFusion
