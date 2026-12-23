import Canon.Lemmas.HigherFusion.Ribbon.Cells.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Cells.CollapseSlide

/-!
# Chains of framed maps of stratified spaces

Every framed map of the stratified spaces of two cells is, up to homotopy, the restriction of a
framed map of their strand regions: collapse the slabs, apply the map and include.  So the chains of
framed maps of strand regions with a restriction to the stratified spaces are, up to homotopy, the
chains of framed maps of stratified spaces.

## Main results

* `HigherFusion.isWeakEquivalence_pairToThin`: restricting the maps to the stratified spaces is a
  weak equivalence on chains.
-/

open CategoryTheory HigherBord HigherCat Opposite Simplicial

noncomputable section

namespace HigherFusion

open Region

variable {p q : ℕ}

namespace SimplexCell

variable (J K : SimplexCell q) (f : Map K.cell.region J.cell.region)
  (α : Fin (p + 1) →o Fin (q + 1)) (β : (Δ[1] : SSet.{0}) _⦋q⦌)

/-- Collapsing, applying a map and including is natural in the parameters. -/
theorem collapseMap_comp_restrict :
    (K.cell.collapseMap.comp (f.comp J.cell.inclusionMap)).alongOperator α =
      (K.cell.restrictParam α).collapseMap.comp
        (Map.comp (f.alongOperator α) (J.cell.restrictParam α).inclusionMap) := by
  rw [Cell.collapseMap_restrictParam, Cell.inclusionMap_restrictParam]
  rfl

/-- Including, collapsing and applying a map is natural in the parameters. -/
theorem inclusionMap_comp_restrict :
    ((K.cell.inclusionMap.comp K.cell.collapseMap).comp f).alongOperator α =
      ((K.cell.restrictParam α).inclusionMap.comp (K.cell.restrictParam α).collapseMap).comp
        (f.alongOperator α) := by
  rw [Cell.collapseMap_restrictParam, Cell.inclusionMap_restrictParam]
  rfl

/-- Slides before maps of stratified spaces are natural in the parameters. -/
theorem thinSlide_comp_restrict : ((K.cell.thinSlide β).comp f).alongOperator α =
    ((K.cell.restrictParam α).thinSlide
      ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)).comp (f.alongOperator α) := by
  rw [Cell.thinSlide_restrictParam]
  rfl

/-- Slides before maps of strand regions are natural in the parameters. -/
theorem fatSlide_comp_restrict (f : Map K.cell.fatRegion J.cell.fatRegion) :
    ((K.cell.fatSlide β).comp f).alongOperator α =
      ((K.cell.restrictParam α).fatSlide
        ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β)).comp (f.alongOperator α) := by
  rw [Cell.fatSlide_restrictParam]
  rfl

end SimplexCell

/-- A framed map of stratified spaces, extended to the strand regions by the collapse. -/
def thinToPair (q : ℕ) : RegionCell Cell.region q ⥤q PairCell q where
  obj J := J
  map {J K} f := ⟨(K.cell.collapseMap.comp (Map.comp f J.cell.inclusionMap),
    (K.cell.inclusionMap.comp K.cell.collapseMap).comp f), by simp only [Map.comp_assoc]⟩

/-- The slides before the framed maps of stratified spaces. -/
def thinSlides (β : (Δ[1] : SSet.{0}) _⦋q⦌) :
    RegionCell Cell.region q ⥤q RegionCell Cell.region q where
  obj J := J
  map {_ K} f := (K.cell.thinSlide β).comp f

/-- The slides before the framed maps of strand regions with a restriction. -/
def pairSlides (β : (Δ[1] : SSet.{0}) _⦋q⦌) : PairCell q ⥤q PairCell q where
  obj J := J
  map {_ K} f := ⟨((K.cell.fatSlide β).comp f.1.1, (K.cell.thinSlide β).comp f.1.2), by
    rw [← Map.comp_assoc, Cell.inclusionMap_comp_fatSlide, Map.comp_assoc, f.2, Map.comp_assoc]⟩

/-- **Framed maps of strand regions with a restriction to the stratified spaces and framed maps of
stratified spaces have the same chains**, up to weak equivalence. -/
theorem isWeakEquivalence_pairToThin (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((levelNerveMap pairToThin).app N) := by
  refine isWeakEquivalence_levelNerveMap pairToThin (fun L => thinToPair L.unop.len)
    (fun α => ?_) ⟨fun _ β => pairSlides β, fun α β => ?_, fun L => ?_, fun L => ?_⟩
      ⟨fun _ β => thinSlides β, fun α β => ?_, fun L => ?_, fun L => ?_⟩ N
  · exact Prefunctor.ext (fun _ => rfl) fun J K f => Subtype.ext (Prod.ext
      (SimplexCell.collapseMap_comp_restrict J K f α.unop.toOrderHom)
      (SimplexCell.inclusionMap_comp_restrict J K f α.unop.toOrderHom))
  · exact Prefunctor.ext (fun _ => rfl) fun J K f => Subtype.ext (Prod.ext
      (SimplexCell.fatSlide_comp_restrict J K α.unop.toOrderHom β f.1.1)
      (SimplexCell.thinSlide_comp_restrict J K f.1.2 α.unop.toOrderHom β))
  · exact Prefunctor.ext (fun _ => rfl) fun J K f => Subtype.ext (Prod.ext
      ((congrArg (Map.comp · f.1.1) (Cell.fatSlide_zero _)).trans (Map.id_comp _))
      ((congrArg (Map.comp · f.1.2) (Cell.thinSlide_zero _)).trans (Map.id_comp _)))
  · exact Prefunctor.ext (fun _ => rfl) fun J K f => Subtype.ext (Prod.ext
      ((congrArg (Map.comp · f.1.1) (Cell.fatSlide_one _)).trans
        ((Map.comp_assoc _ _ _).trans (congrArg _ f.2)))
      (congrArg (Map.comp · f.1.2) (Cell.thinSlide_one _)))
  · exact Prefunctor.ext (fun _ => rfl) fun J K f =>
      SimplexCell.thinSlide_comp_restrict J K f α.unop.toOrderHom β
  · exact Prefunctor.ext (fun _ => rfl) fun J K f =>
      (congrArg (Map.comp · f) (Cell.thinSlide_zero _)).trans (Map.id_comp _)
  · exact Prefunctor.ext (fun _ => rfl) fun J K f =>
      congrArg (Map.comp · f) (Cell.thinSlide_one _)

end HigherFusion

end
