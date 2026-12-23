import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.FrameArrows
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.StandardFixedPoint

/-!
# Ribbon functors are the functors of homotopy fixed points

Ribbon (∞,1)-categories are homotopy fixed points of the rotations on rigid braided monoidal
(∞,1)-categories.  So the functors between two of them are those of fixed points: the mapping space
in the (∞,1)-category of homotopy fixed points.  The space of coherent transformations between their
diagrams on pictures is this mapping space.

## Main result

* `HigherFusion.RibbonCategory.exists_isWeakEquivalence_functors_mapSpace`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra Supplements
open scoped SSet.modelCategoryQuillen

namespace HigherFusion.RibbonCategory

/-- **Ribbon functors are the functors of homotopy fixed points.**  The space of ribbon functors
between two ribbon (∞,1)-categories is weakly equivalent to the mapping space between their homotopy
fixed points, in the (∞,1)-category of homotopy fixed points of the rotations on rigid braided
monoidal (∞,1)-categories.  A strict ribbon functor goes to its constant family over all frames, up
to homotopy. -/
theorem exists_isWeakEquivalence_functors_mapSpace (C D : RibbonCategory) :
    ∃ f : CobordismLurie.liftSSet (C.functors D.toRotatedPictureExtension) ⟶
      mapSpace fixedPointSpace (fixedPointSpace.point C.fixedPoint)
        (fixedPointSpace.point D.fixedPoint), IsWeakEquivalence f ∧ ∀ u : C.G ⟶ D.G,
          SSet.mapπ₀ (f ≫ hoPullback.fst _ _) (SSet.π₀.mk (ULift.up (coherentNat.ofNatTrans u))) =
            SSet.π₀.mk (fixedPointSpace.arrow C.isCalculusFamily_cobar D.isCalculusFamily_cobar
              (cobar.map u)) := by
  have := kanComplex_fixedPointSpace_zero
  have := kanComplex_tensor (fixedPointSpace _⦋0⦌) (fixedPointSpace _⦋0⦌)
  have := fibration_ends_fixedPointSpace
  have : SSet.KanComplex (fixedPointSpace _⦋1⦌) := isFibrant_of_fibration (ends fixedPointSpace)
  obtain ⟨a, ha, ha'⟩ := RotatedPictureExtension.exists_isWeakEquivalence_functors
    C.toRotatedPictureExtension D.toRotatedPictureExtension
  obtain ⟨b, hb, hb'⟩ := exists_isWeakEquivalence_coherentNat_mapSpace C.isCalculusFamily_cobar
    D.isCalculusFamily_cobar (isInjectivelyFibrant_cobar fun J => D.kanComplex J)
  obtain ⟨c, hc, hc'⟩ := C.exists_isWeakEquivalence_mapSpace D
  refine ⟨CobordismLurie.liftSSet.map a ≫ b ≫ c,
    (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map ha).comp (hb.comp hc),
      fun u => ?_⟩
  let K := CobordismLurie.liftSSet (coherentNat (cobar C.G) (cobar D.G))
  have h := congrArg (SSet.π₀.lift (fun x => SSet.π₀.mk (X := K) (ULift.up x)) fun x y e =>
    SSet.π₀.sound (show SSet.Edge (X := K) (ULift.up x) (ULift.up y) from
      ⟨ULift.up e.edge, congrArg ULift.up e.src_eq, congrArg ULift.up e.tgt_eq⟩)) (ha' u)
  refine (congrArg (SSet.mapπ₀ (c ≫ hoPullback.fst _ _)) ((congrArg (SSet.mapπ₀ b) h).trans
    (hb' (cobar.map u)))).trans ?_
  rw [mapπ₀_eq_of_homotopyClass_mk_eq hc']
  refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ (hoPullback.fst _ _)).symm.trans ?_)
  rw [hoPullback.lift_fst]
  exact SSet.yonedaEquiv_const _

end HigherFusion.RibbonCategory
