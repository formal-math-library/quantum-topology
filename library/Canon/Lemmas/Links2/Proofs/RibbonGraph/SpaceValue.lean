import Canon.Lemmas.Links2.Proofs.RibbonGraph.DrawnGraph
import Canon.Lyubashenko.Proofs.Bichrome.PresentedColours

/-!
# The values of closed ribbon graphs in space

The proofs give a closed graph in space, coloured by a ribbon category with scalar endomorphisms of
the unit, a value: the scalar of a sliced diagram of it. The official functor of Reshetikhin and
Turaev `RibbonDiagramB.eval` sends a closed expression in elementary graphs to an endomorphism of
the unit. This endomorphism is the multiple of the identity by the value.

## Main results

* `eval_eq_diagramValue`: for a sliced diagram and the expressions of its class.
* `eval_eq_value`: for a graph in space and the expressions that present it.
-/

universe w v u

open CategoryTheory MonoidalCategory Set
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB.OtherBridge Lyubashenko.Bichrome
open RibbonGraphB (isEmbeddingOn_ofCoords3)

noncomputable section

namespace Published2.Links.RibbonGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- The official value of a closed expression is the multiple of the identity by the value of every
sliced diagram of its class. -/
theorem eval_eq_diagramValue
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {d : ClosedRibbonGraphDiagram C} (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E) :
    RibbonDiagramB.eval (TensorCat.otherTwist C) E = RibbonValue.diagramValue k d • 𝟙 (𝟙_ C) := by
  have h := evaluation_map_sliced (TensorCat.otherTwist C) (fun _ => rfl) E
  rw [← hd] at h
  refine Eq.trans ?_ (endScalar_smul_id (X := 𝟙_ C) _).symm
  exact ((Category.id_comp _).symm.trans h.symm).trans (Category.comp_id _)

/-- **The official value of an expression is the value of the graph in space that it presents**,
as a multiple of the identity of the unit. -/
theorem eval_eq_value
    {D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : D.IsPresentedBy E) (R : D.Realisation) :
    RibbonDiagramB.eval (TensorCat.otherTwist C) E =
      RibbonValue.value k (R.embedded D.colourLabelling isEmbeddingOn_ofCoords3 (subset_univ _)
        D.not_isFree_empty) • 𝟙 (𝟙_ C) := by
  obtain ⟨D₁, hD₁, hdef₁⟩ := hE
  obtain ⟨d, hd⟩ : ∃ d : SlicedTangle C (BracketedColour C) [] [],
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = rowsReading.value E := Quotient.exists_rep _
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn (rowsExpression d.slices d.isPath)
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hrows : rowsReading.value E = rowsReading.value (rowsExpression d.slices d.isPath) :=
    hd.symm.trans ((rowsValue_rowsExpression d).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  have hdef : D₁.IsDeformableTo D' :=
    (isomorphic_of_rowsValue_eq hrows hD₁ hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  obtain ⟨R₁⟩ := D₁.exists_realisation
  have hiso {A B : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} (h : A.IsDeformableTo B) :=
    h.isIsotopic (Lab := fun K => (idTransfer C).labelling K) (F := id)
      isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p) (fun _ _ => rfl)
      (fun K K' _ _ he ha => (idTransfer C).labelling_lab_eq K K' he ha)
  obtain ⟨G, hG, hdraw⟩ := exists_isDrawing_of_figure_eq d D' R' hD'
  have hslices : (idTransfer C).mapDiagram (forgetWord d) = forgetWord d :=
    SlicedTangle.ext (slices_mapDiagram_idTransfer _)
  rw [hslices] at hdraw
  have hRG := Relation.EqvGen.trans _ _ _ (.symm _ _ (hiso hdef₁ R₁ R))
    (.trans _ _ _ (hiso hdef R₁ R') hG)
  rw [RibbonGraphB.Diagram.colourLabelling_eq_labelling,
    RibbonValue.value_eq_of_isDrawing hRG hdraw]
  exact eval_eq_diagramValue (sliced_eq_forget hd.symm).symm

end Published2.Links.RibbonGraph
