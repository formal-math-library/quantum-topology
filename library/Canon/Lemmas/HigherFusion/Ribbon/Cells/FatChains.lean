import Canon.Lemmas.HigherFusion.Ribbon.Cells.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Cells.CollapseSlide

/-!
# Chains of framed maps of strand regions

A framed map of the strand regions of two cells need not carry the stratified space of the one to
that of the other, but it does so if the collapse of the slabs follows it, and the slide to the
collapse is a homotopy.  So the chains of framed maps of strand regions with a restriction to the
stratified spaces are, up to homotopy, the chains of all framed maps of strand regions.

## Main definitions

* `HigherFusion.PairCell.slide β J`: the slide of a cell as an endomorphism.

## Main results

* `HigherFusion.isWeakEquivalence_pairToFat`: forgetting the restrictions of the maps to the
  stratified spaces is a weak equivalence on chains.
-/

open CategoryTheory HigherCat Opposite Simplicial

noncomputable section

namespace HigherFusion

open Region

variable {p q : ℕ}

namespace PairCell

/-- The slide of a cell towards the collapse of its slabs, as an endomorphism. -/
def slide (β : (Δ[1] : SSet.{0}) _⦋q⦌) (J : PairCell q) : J ⟶ J :=
  ⟨(J.cell.fatSlide β, J.cell.thinSlide β), J.cell.inclusionMap_comp_fatSlide β⟩

/-- The slide is natural in the operators on the parameters. -/
theorem slide_restrict (α : Fin (p + 1) →o Fin (q + 1)) (β : (Δ[1] : SSet.{0}) _⦋q⦌)
    (J : PairCell q) : (restrict α).map (slide β J) =
      slide ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) ((restrict α).obj J) :=
  Subtype.ext (Prod.ext (J.cell.fatSlide_restrictParam β α).symm
    (J.cell.thinSlide_restrictParam β α).symm)

/-- The slide begins at the identity. -/
theorem slide_zero (J : PairCell q) : slide (SSet.stdSimplex.const 1 0 (op ⦋q⦌)) J = 𝟙 J :=
  Subtype.ext (Prod.ext J.cell.fatSlide_zero J.cell.thinSlide_zero)

end PairCell

namespace SimplexCell

variable (J K : SimplexCell q) (f : Map K.cell.fatRegion J.cell.fatRegion)
  (α : Fin (p + 1) →o Fin (q + 1))

/-- Applying a map, collapsing and including is natural in the parameters. -/
theorem comp_collapseMap_restrict :
    (f.comp (J.cell.collapseMap.comp J.cell.inclusionMap)).alongOperator α =
      Map.comp (f.alongOperator α)
        ((J.cell.restrictParam α).collapseMap.comp (J.cell.restrictParam α).inclusionMap) := by
  rw [Cell.collapseMap_restrictParam, Cell.inclusionMap_restrictParam]
  rfl

/-- Including, applying a map and collapsing is natural in the parameters. -/
theorem inclusionMap_comp_collapseMap_restrict :
    ((K.cell.inclusionMap.comp f).comp J.cell.collapseMap).alongOperator α =
      Map.comp ((K.cell.restrictParam α).inclusionMap.comp (f.alongOperator α))
        (J.cell.restrictParam α).collapseMap := by
  rw [Cell.collapseMap_restrictParam, Cell.inclusionMap_restrictParam]
  rfl

end SimplexCell

/-- A framed map of strand regions followed by the collapse, with its restriction to the stratified
spaces. -/
def fatToPair (q : ℕ) : RegionCell Cell.fatRegion q ⥤q PairCell q where
  obj J := J
  map {J K} f := ⟨(Map.comp f (J.cell.collapseMap.comp J.cell.inclusionMap),
    (K.cell.inclusionMap.comp f).comp J.cell.collapseMap), by simp only [Map.comp_assoc]⟩

/-- **Framed maps of strand regions with a restriction to the stratified spaces and all framed maps
of strand regions have the same chains**, up to weak equivalence. -/
theorem isWeakEquivalence_pairToFat (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((levelNerveMap pairToFat).app N) := by
  refine isWeakEquivalence_levelNerveMap pairToFat (fun L => fatToPair L.unop.len) (fun α => ?_)
    (isLevelHomotopic_comp (𝒞 := pairCells) (s := fun L => PairCell.slide (q := L.unop.len))
      (fun α => PairCell.slide_restrict α.unop.toOrderHom) (fun _ => PairCell.slide_zero)
      fun L J K f => Subtype.ext (Prod.ext ?_ ?_))
    (isLevelHomotopic_comp (𝒞 := fatCells)
      (s := fun L β J => (PairCell.slide (q := L.unop.len) β J).1.1)
      (fun α β J => congrArg (fun f => f.1.1) (PairCell.slide_restrict α.unop.toOrderHom β J))
      (fun _ J => congrArg (fun f => f.1.1) (PairCell.slide_zero J)) fun L J K f => ?_) N
  · exact Prefunctor.ext (fun _ => rfl) fun J K f => Subtype.ext (Prod.ext
      (SimplexCell.comp_collapseMap_restrict J K f α.unop.toOrderHom)
      (SimplexCell.inclusionMap_comp_collapseMap_restrict J K f α.unop.toOrderHom))
  · exact congrArg (Map.comp f.1.1) J.cell.fatSlide_one
  · exact (congrArg (Map.comp f.1.2) J.cell.thinSlide_one).trans
      ((Map.comp_assoc _ _ _).symm.trans (congrArg (Map.comp · _) f.2.symm))
  · exact congrArg (Map.comp f) J.cell.fatSlide_one

end HigherFusion

end
