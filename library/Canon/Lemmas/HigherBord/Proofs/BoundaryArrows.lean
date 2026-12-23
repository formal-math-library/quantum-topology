import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.BoundaryPush
import Canon.Lemmas.Checks.FunctorSpace.Complete

/-!
# Boundary theories as 1-morphisms out of the unit

A functor on the 3-dimensional framed bordisms with boundary theory has a 1-morphism out of the
unit, its value at the half-interval.  It is a boundary theory for a framed theory `Z` exactly when
this 1-morphism ends at `Z(+)`, and in a target with duals the 1-morphism determines it.  So there
the boundary theories for `Z` are the 1-morphisms from the unit to `Z(+)`.

## Main results

* `HigherBord.isFramedBoundaryTheory_iff_isEquivalentObj`: boundary theories by their 1-morphism.
* `HigherBord.exists_isFramedBoundaryTheory_of_arrow`,
  `HigherBord.isEquivalentObj_iff_evalHalfInterval`: every 1-morphism from the unit to `Z(+)`
  belongs to a boundary theory for `Z`, unique up to equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismProgram
open HigherFusion

namespace HigherBord

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Functors to a symmetric monoidal `(∞, n)`-category are equivalent when they lie in one
component. -/
theorem isEquivalentObj_symmMonoidalFun_iff {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hB : IsSymmetricMonoidalComplete B) (F G : (symmMonoidalFun A B).Obj) :
    IsEquivalentObj (symmMonoidalFun A B) F G ↔ SSet.π₀.mk F = SSet.π₀.mk G :=
  isEquivalentObj_iff_of_isCompleteNFoldSegal
    (Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A hB.2) F G

/-- **A boundary theory for `Z` is a functor whose 1-morphism out of the unit ends at `Z(+)`.**
The 1-morphism of a functor on the framed bordisms with boundary theory is its value at the
half-interval. -/
theorem isFramedBoundaryTheory_iff_isEquivalentObj (hC : IsSymmetricMonoidalComplete C)
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)
    (Z : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) :
    IsFramedBoundaryTheory Zb Z ↔ IsEquivalentObj (C.obj (1 : ℕ))
      (unitSourceArrowsTarget C ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb))
      ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z) := by
  have h := isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ))
  refine (isEquivalentObj_symmMonoidalFun_iff hC _ _).trans (Iff.trans ⟨fun e => ?_, fun e => ?_⟩
    (h _ _).symm)
  · exact (π₀_evalPoint_precomp_inclusion Zb).symm.trans
      (congrArg (SSet.mapπ₀ (PBordFrGamma.evalPoint 3 C)) e)
  · exact FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj (by decide) hC _ _
      ((h _ _).2 ((π₀_evalPoint_precomp_inclusion Zb).trans e))

/-- In a target with duals, functors on the framed bordisms with boundary theory are equivalent
when their 1-morphisms out of the unit are. -/
theorem isEquivalentObj_iff_evalHalfInterval (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (Zb Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    IsEquivalentObj (symmMonoidalFun (freeBoundaryBord 2) C) Zb Zb' ↔
      SSet.π₀.mk ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb) =
        SSet.π₀.mk ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb') :=
  (isEquivalentObj_symmMonoidalFun_iff hC Zb Zb').trans
    (cobordism_hypothesis_free_boundary_proved 2 C hC hD).2.1.bijective_mapπ₀.1.eq_iff.symm

/-- **Every 1-morphism from the unit to `Z(+)` belongs to a boundary theory for `Z`**, in a target
with duals. -/
theorem exists_isFramedBoundaryTheory_of_arrow (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) {Z : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {f : (unitSourceArrows (n := 2) C) _⦋0⦌} (hf : IsEquivalentObj (C.obj (1 : ℕ))
      (unitSourceArrowsTarget C f) ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z)) :
    ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj, IsFramedBoundaryTheory Zb Z ∧
      SSet.π₀.mk ((evalHalfInterval 2 C).app (op ⦋0⦌) Zb) = SSet.π₀.mk f := by
  have h := isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ))
  obtain ⟨c, hc⟩ :=
    (cobordism_hypothesis_free_boundary_proved 2 C hC hD).2.1.bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨Zb, rfl⟩ := c.mk_surjective
  refine ⟨Zb, (isFramedBoundaryTheory_iff_isEquivalentObj hC Zb Z).2 ((h _ _).2 ?_), hc⟩
  exact (congrArg (SSet.mapπ₀ (unitSourceArrows.arrow (n := 2) C ≫
    (C.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op)) hc).trans ((h _ _).1 hf)

end HigherBord
