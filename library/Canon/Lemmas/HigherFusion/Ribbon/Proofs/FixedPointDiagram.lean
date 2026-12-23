/-
Ribbon categories are the homotopy fixed points of the rotations.
-/
import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Unique

/-!
# Ribbon categories and homotopy fixed points

A ribbon (∞,1)-category is given in the library as a homotopy fixed point of the rotations with a
diagram on rotated pictures that presents it.  The diagram is no more than the fixed point: there is
always one, and it is unique up to weak equivalence.

## Main results

* `HigherFusion.RibbonCategory.exists_eq_fixedPoint_and_homotopic_iff`.
* `HigherFusion.RotatedPictureExtension.exists_isFixedPoint_presents`: the diagrams.
-/

open CategoryTheory Simplicial HigherBord HigherCat

namespace HigherFusion

/-- **Ribbon categories are homotopy fixed points.**  Every homotopy fixed point for the action of
`SO(3)` on the ∞-groupoid of rigid braided monoidal (∞,1)-categories is that of a ribbon category,
and the fixed points of two ribbon categories are homotopic if and only if there is a weak
equivalence from the diagram of the one to the fibrant replacement of the diagram of the other. -/
theorem RibbonCategory.exists_eq_fixedPoint_and_homotopic_iff :
    (∀ x : (homotopyFixedPoints Supplements.rotations Supplements.Brd) _⦋0⦌,
      ∃ D : RibbonCategory, D.fixedPoint = x) ∧
    ∀ D D' : RibbonCategory, SSet.π₀.mk D.fixedPoint = SSet.π₀.mk D'.fixedPoint ↔
      ∃ w : D.G ⟶ cobar D'.G, ∀ J, IsWeakEquivalence (w.app J) := by
  refine ⟨fun x => ?_, fun D D' => D.presents.mk_eq_iff D'.presents
    (isInjectivelyFibrant_cobar D'.kanComplex) (cobar.unit D'.G)
      (cobar.isWeakEquivalence_unit_app D'.G)⟩
  obtain ⟨C, hY, ha, hk, hx⟩ := Supplements.exists_extension_presents x
  exact ⟨{ C with
    isKMonoidal := hY
    isComplete := hY.1.2.2.1 (Fin.last 2) le_rfl
    hasAdjoints := ha
    isRightKanExtension := hk
    fixedPoint := x
    presents := hx }, rfl⟩

/-- **The diagrams of homotopy fixed points.**  Every homotopy fixed point for the action of `SO(3)`
on the ∞-groupoid of rigid braided monoidal (∞,1)-categories is presented by a diagram that is a
fixed point, and every such diagram presents a homotopy fixed point. -/
theorem RotatedPictureExtension.exists_isFixedPoint_presents :
    (∀ x : (homotopyFixedPoints Supplements.rotations Supplements.Brd) _⦋0⦌,
      ∃ C : RotatedPictureExtension, C.IsFixedPoint ∧ Supplements.Presents C.G x) ∧
    ∀ C : RotatedPictureExtension, C.IsFixedPoint → ∃ x, Supplements.Presents C.G x := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨D, rfl⟩ := RibbonCategory.exists_eq_fixedPoint_and_homotopic_iff.1 x
    exact ⟨D.toRotatedPictureExtension, D.isFixedPoint, D.presents⟩
  · rintro _ ⟨D, rfl⟩
    exact ⟨D.fixedPoint, D.presents⟩

end HigherFusion
