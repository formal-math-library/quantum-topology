import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Kan
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Unique
import Canon.HigherFusion.Ribbon.Functors
import Canon.Lemmas.HigherFusion.Ribbon.BraidedSpace
import Canon.Lemmas.FurtherNotions.MappingSpace.Ends

/-!
# The fixed point of a ribbon category and the resolution of its diagram

The homotopy fixed point of a ribbon category lies in the component of the one given by the cobar
resolution of its diagram on pictures.  Mapping spaces depend only on the components of their ends,
and ribbon functors are the coherent transformations of these resolutions, so that the resolutions
can take the place of the ribbon categories on both sides.

## Main results

* `HigherFusion.RibbonCategory.exists_isWeakEquivalence_mapSpace`: mapping spaces.
* `HigherFusion.RotatedPictureExtension.exists_isWeakEquivalence_functors`: ribbon functors.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The homotopy fixed points form an ∞-groupoid. -/
theorem kanComplex_fixedPointSpace_zero : SSet.KanComplex (fixedPointSpace _⦋0⦌) :=
  have := kanComplex_brd
  have : SSet.KanComplex (braidedSpace.obj (op ⦋0⦌)) := kanComplex_of_isIso brdStrings.inv
  FusionFieldTheory.kanComplex_equivariantHom_of_free fun _ p =>
    smulApp_universalSpace_injective rotations p

/-- **Homotopy fixed points in one component have the same maps**, up to weak equivalence. -/
theorem exists_isWeakEquivalence_mapSpace_point [SSet.KanComplex (fixedPointSpace _⦋1⦌)]
    {x x' y y' : (homotopyFixedPoints rotations Brd) _⦋0⦌} (hx : SSet.π₀.mk x = SSet.π₀.mk x')
    (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    ∃ e : mapSpace fixedPointSpace (fixedPointSpace.point x) (fixedPointSpace.point y) ⟶
      mapSpace fixedPointSpace (fixedPointSpace.point x') (fixedPointSpace.point y'),
        IsWeakEquivalence e ∧ HomotopyClass.mk (e ≫ hoPullback.fst _ _) =
          HomotopyClass.mk (hoPullback.fst _ _) :=
  have := kanComplex_fixedPointSpace_zero
  exists_isWeakEquivalence_mapSpace
    (congrArg (SSet.mapπ₀ (FusionFieldTheory.mapFixedPoints brdStrings.hom)) hx)
    (congrArg (SSet.mapπ₀ (FusionFieldTheory.mapFixedPoints brdStrings.hom)) hy)

end Supplements

namespace HigherFusion

open Supplements

/-- The constant family of the cobar resolution of the diagram of a ribbon category consists of
calculi. -/
theorem RibbonCategory.isCalculusFamily_cobar (C : RibbonCategory) :
    IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ cobar C.G) :=
  isCalculusFamily_constant C.toRotatedPictureExtension C.isKMonoidal C.hasAdjoints
    C.isRightKanExtension

/-- **The homotopy fixed point of a ribbon category** lies in the component of the one that the
cobar resolution of its diagram gives. -/
theorem RibbonCategory.mk_fixedPoint (C : RibbonCategory) :
    SSet.π₀.mk C.fixedPoint = SSet.π₀.mk (Brd.fixedPoint (cobar C.G) C.isCalculusFamily_cobar) :=
  C.presents.mk_eq (presents_fixedPoint _) fun _ => C.kanComplex _

/-- **The mapping space between the homotopy fixed points of two ribbon categories** is that between
the constant families of the cobar resolutions of their diagrams, up to weak equivalence. -/
theorem RibbonCategory.exists_isWeakEquivalence_mapSpace [SSet.KanComplex (fixedPointSpace _⦋1⦌)]
    (C D : RibbonCategory) :
    ∃ e : mapSpace fixedPointSpace
          (fixedPointSpace.point (Brd.fixedPoint (cobar C.G) C.isCalculusFamily_cobar))
          (fixedPointSpace.point (Brd.fixedPoint (cobar D.G) D.isCalculusFamily_cobar)) ⟶
        mapSpace fixedPointSpace (fixedPointSpace.point C.fixedPoint)
          (fixedPointSpace.point D.fixedPoint), IsWeakEquivalence e ∧
            HomotopyClass.mk (e ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) :=
  exists_isWeakEquivalence_mapSpace_point C.mk_fixedPoint.symm D.mk_fixedPoint.symm

/-- **Ribbon functors are the coherent transformations of the cobar resolutions**, up to weak
equivalence, and a strict ribbon functor goes to its cobar resolution. -/
theorem RotatedPictureExtension.exists_isWeakEquivalence_functors (C D : RotatedPictureExtension) :
    ∃ e : C.functors D ⟶ coherentNat (cobar C.G) (cobar D.G), IsWeakEquivalence e ∧
      ∀ u : C.G ⟶ D.G, SSet.mapπ₀ e (SSet.π₀.mk (coherentNat.ofNatTrans u)) =
        SSet.π₀.mk (coherentNat.ofNatTrans (cobar.map u)) := by
  have hD (J : PictureCellᵒᵖ) : SSet.KanComplex (D.G.obj J) := D.kanComplex _
  have hD' (J : PictureCellᵒᵖ) : SSet.KanComplex ((cobar D.G).obj J) :=
    coherentNat.kanComplex_of_kanComplex hD
  have : SSet.KanComplex (coherentNat C.G (cobar D.G)) := coherentNat.kanComplex_of_kanComplex hD'
  have : SSet.KanComplex (coherentNat (cobar C.G) (cobar D.G)) :=
    coherentNat.kanComplex_of_kanComplex hD'
  obtain ⟨g, hg, hg'⟩ := (coherentNat.isWeakEquivalence_precomp (cobar.unit C.G)
    (cobar.isWeakEquivalence_unit_app C.G) hD').exists_homotopyInverse
  refine ⟨_, (coherentNat.isWeakEquivalence_postcomp C.G (cobar.unit D.G)
    (cobar.isWeakEquivalence_unit_app D.G) hD hD').comp
      (isWeakEquivalence_of_homotopyInverse _ _ hg' hg), fun u => ?_⟩
  refine Eq.trans (congrArg (fun z => SSet.π₀.mk (g.app _ z)) ?_) (congrFun
    (mapπ₀_eq_of_homotopyClass_mk_eq hg) (SSet.π₀.mk (coherentNat.ofNatTrans (cobar.map u))))
  exact (coherentNat.postcomp_ofNatTrans u (cobar.unit D.G)).trans
    ((congrArg coherentNat.ofNatTrans (cobar.unit_map u).symm).trans
      (coherentNat.precomp_ofNatTrans (cobar.unit C.G) (cobar.map u)).symm)

end HigherFusion

end
