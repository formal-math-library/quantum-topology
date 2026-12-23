import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CalculusValues
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CellValues
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FamilyStrings
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Kan
import Canon.Lemmas.Supplements.HigherCat.KanTarget

/-!
# `Brd` is the ∞-groupoid of rigid braided monoidal (∞,1)-categories

The simplices of `Brd` are families of graphical calculi.  The nerve of the category of rigid
braided monoidal (∞,1)-categories and their equivalences has the same homotopy type: both are
compared with the values on cells, which determine a category as well as its calculus.

## Main result

* `Supplements.exists_isWeakEquivalence_nerve_brd`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

namespace Supplements

/-- Equivalent values on cells lie in one component. -/
theorem CellValues.mk_eq_mk {M M' : CellValues} (h : AreEquivalent M.diagram M'.diagram) :
    (SSet.π₀.mk (nerveEquiv.symm M) : SSet.π₀ (nerve CellValues)) =
      SSet.π₀.mk (nerveEquiv.symm M') := by
  obtain ⟨N, a, a', hN, ha, ha'⟩ := h
  obtain ⟨C, hC⟩ := M.property.2
  let N' : CellValues := ⟨N, hN, C, (AreEquivalent.of_isWeakEquivalence hN a ha).symm.trans hC⟩
  exact (SSet.π₀.sound (nerve.edgeMk (show M ⟶ N' from ⟨a, ha⟩))).trans
    (SSet.π₀.sound (nerve.edgeMk (show M' ⟶ N' from ⟨a', ha'⟩))).symm

/-- A category and its calculus have equivalent values on cells. -/
theorem mk_cellValues_eq (C : RigidBraided) {x : Brd _⦋0⦌} {Γ : FramedPictureKanExtension C.diagram}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :
    SSet.mapπ₀ (nerveMap cellValues) (SSet.π₀.mk (nerveEquiv.symm C)) =
      SSet.mapπ₀ (nerveMap calculusValues) (SSet.π₀.mk (nerveEquiv.symm ⟨x.1, x.2⟩)) := by
  refine (congrArg SSet.π₀.mk (nerveMap_app_mk₀ cellValues C)).trans (Eq.trans ?_
    (congrArg SSet.π₀.mk (nerveMap_app_mk₀ calculusValues ⟨x.1, x.2⟩)).symm)
  exact CellValues.mk_eq_mk ((areEquivalent_values C.kanComplex Γ).symm.trans
    (.of_iso (fun _ => x.2.kanComplex _) (Functor.isoWhiskerLeft _ e)))

/-- **`Brd` is the ∞-groupoid of rigid braided monoidal (∞,1)-categories**: a weak equivalence from
the nerve of the category of these categories, given by their double deloopings, and their
equivalences takes each of them to its graphical calculus. -/
theorem exists_isWeakEquivalence_nerve_brd :
    ∃ f : nerve (EquivalenceCategory fun Y : NUpleSimplicialSpace.{0} 3 =>
        IsKMonoidal 2 0 Y ∧ HasAdjoints Y) ⟶ Brd, IsWeakEquivalence f ∧
      ∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
        Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (f.app (op ⦋0⦌) (.mk₀ C)).1) := by
  have := kanComplex_brd
  obtain ⟨r, hr, hr'⟩ := exists_extension_along isWeakEquivalence_brdToDiag (𝟙 Brd)
  obtain ⟨g, hg, hg'⟩ := exists_extension_along isWeakEquivalence_nerveMap_calculusValues
    (verticesToDiag ≫ r)
  choose x Γ e using fun C : RigidBraided =>
    exists_vertex_of_isKMonoidal C.property.1 C.property.2
  obtain ⟨f, hf, hf'⟩ := exists_eq_on_vertices (nerveMap cellValues ≫ g)
    (fun C => x (nerveEquiv C)) fun C => by
      obtain ⟨C, rfl⟩ := nerveEquiv.symm.surjective C
      refine (congrArg (SSet.mapπ₀ g) (mk_cellValues_eq C (e C).some)).trans ?_
      refine (congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hg) (SSet.π₀.mk _)).trans ?_
      refine (congrArg (fun y => SSet.π₀.mk (r.app (op ⦋0⦌) y)) (verticesToDiag_app_mk₀ _)).trans ?_
      exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hr) (SSet.π₀.mk (x C))
  refine ⟨f, (isWeakEquivalence_nerveMap_cellValues.comp (hg' (isWeakEquivalence_verticesToDiag.comp
    (hr' (isWeakEquivalence_id _))))).of_homotopyClass_eq hf, fun C => ⟨Γ C, ?_⟩⟩
  have := hf' (.mk₀ C : ComposableArrows RigidBraided 0)
  exact this ▸ e C

end Supplements
