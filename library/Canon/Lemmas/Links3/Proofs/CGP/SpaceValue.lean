/-
The renormalised value of a closed ribbon graph in space is that of its diagrams in the cube.
-/
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Lemmas.Links3.Proofs.CGP.SpaceGraph
import Canon.Lemmas.Links3.Proofs.CGP.TypicalValue

/-!
# Renormalised values of graphs in space

The proofs evaluate a closed ribbon graph in space through a drawing of an isotopic graph by a word
of slices, and give a graph without a value the value zero.  The official invariant `F'` is a
relation between the closed ribbon diagrams of the cube and their values.  Every graph in space is
isotopic to one that reads a diagram of the cube, and the values are those of the diagram.

## Main definitions

* `Published3.Links.SpaceGraph.drawing`

## Main results

* `Published3.Links.SpaceGraph.exists_isIsotopic_isReading`
* `Published3.Links.SpaceGraph.hasValue_iff`
* `Published3.Links.SpaceGraph.value_eq_iff`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open QuantumGroup UnrolledSl2
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge Canon.SlicedTangle.DiagramCategory
open Canon (ClosedRibbonGraphDiagram EmbeddedRibbonGraph HasEdgeColouredIn SpaceRibbonGraph)
open Canon.UnrolledWeightModule (IsProjectiveRenormalizedValue)

noncomputable section

namespace Published3.Links.SpaceGraph

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {G G' : SpaceRibbonGraph r}

omit [NeZero r] in
/-- The closed ribbon diagram `Λ` of the cube, drawn in Euclidean space. -/
def drawing (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty) :
    RibbonGraphB.InManifold.Drawing (WeightModuleB r) (Manifold.Orientation.euclidean 3) :=
  .mk Λ univ Skein.ofCoords3 isOpen_univ (subset_univ _) isEmbeddingOn_ofCoords3.smooth
    isEmbeddingOn_ofCoords3.injOn fun p _ => RibbonGraphB.preserves_ofCoords3 p

/-- The graph in space of a ribbon diagram of the cube reads it. -/
theorem isReading_embedded (R : Λ.Realisation) :
    IsReading (R.embedded (CGP.weightLabelling Λ.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
      Λ.not_isFree_empty) (drawing Λ).graph :=
  ⟨drawing Λ, R, rfl, EmbeddedRibbonGraph.isCarriedBy_id _⟩

/-- **Every graph in space is isotopic to one that reads a ribbon diagram of the cube.** -/
theorem exists_isIsotopic_isReading (G : SpaceRibbonGraph r) :
    ∃ (Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty) (G' : SpaceRibbonGraph r),
      G.IsIsotopic G' ∧ IsReading G' (drawing Λ).graph := by
  obtain ⟨G', d', hG, hd⟩ := Canon.Skein.RibbonLevel.exists_isIsotopic_isDrawing G
  obtain ⟨d, rfl⟩ := (CGP.Bridge.transfer r).exists_mapDiagram_eq
    (CGP.Bridge.moduleEquiv r).bijective (s := []) (t := []) d'
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation D
  obtain ⟨G'', hiso, hdraw⟩ := CGP.wordsAreDrawn r _ D R hD
  rw [show forgetWord (bracketWord d) = d from
    Canon.SlicedTangle.ext (slices_forget_bracketWord d)] at hdraw
  exact ⟨D, _, .trans _ _ _ hG (.trans _ _ _ (Canon.Skein.OneWord.isIsotopic_of_isDrawing hd hdraw)
    (.symm _ _ hiso)), isReading_embedded R⟩

/-- A word that draws a graph in space isotopic to one that reads `Λ` is the word of an expression
that presents `Λ`. -/
theorem exists_isPresentedBy (h : IsReading G (drawing Λ).graph) (hG : G.IsIsotopic G')
    {d : ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G'.1)
      ((CGP.Bridge.transfer r).mapDiagram d)) :
    ∃ E, Λ.IsPresentedBy E ∧ homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E := by
  obtain ⟨R⟩ := Λ.exists_realisation
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨RD⟩ := RibbonGraphB.Diagram.exists_realisation D
  obtain ⟨G'', hiso, hdraw⟩ := CGP.wordsAreDrawn r _ D RD hD
  have hfg : forgetWord (bracketWord d) = d :=
    Canon.SlicedTangle.ext (slices_forget_bracketWord d)
  rw [hfg] at hdraw
  refine ⟨_, ⟨D, hD, ?_⟩, ?_⟩
  · exact RibbonGraphB.Exists.isDeformableTo_of_isIsotopic RD R
      (CGP.weightLabelling D.colouring) (CGP.weightLabelling Λ.colouring)
      (fun _ _ h => (CGP.Bridge.moduleEquiv r).injective h)
      (fun c c' h => (CGP.Bridge.transfer r).arrow_eq_of_labelling_lab_eq
        (CGP.Bridge.moduleEquiv r).bijective Λ.colouring D.colouring h)
      CGP.spaceEquiv (.trans _ _ _ hiso (.trans _ _ _
        (Canon.Skein.OneWord.isIsotopic_of_isDrawing hdraw hd) (.trans _ _ _ (.symm _ _ hG)
          (h.isIsotopic (isReading_embedded R)))))
  · have := sliced_eq_forget ((rowsValue_rowsExpression (bracketWord d)).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
    rw [this, hfg]

/-- The renormalised values of a sliced diagram with translated colours are those of the ribbon
graphs of the cube that it draws. -/
theorem isProjectiveRenormalizedValue_iff
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {d : ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : homMk (X := 𝟙_ _) (Y := 𝟙_ _) d = sliced E) (x : ℂ) :
    IsProjectiveRenormalizedValue r ((CGP.Bridge.transfer r).mapDiagram d) x ↔
      CGP.IsRenormalizedValue r Λ x := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have key : ∀ y, Canon.IsRenormalizedValue ℂ (isProjective (WeightModuleB r))
      (fun P hP => t ⟨P, hP⟩) d y → IsProjectiveRenormalizedValue r
        ((CGP.Bridge.transfer r).mapDiagram d) y := fun y hy =>
    CGP.Bridge.isProjectiveRenormalizedValue_mapDiagram ht
      ((SharedLemmasB.isRenormalizedValue_iff_sliced _ (fun _ => rfl) ht.1 hd).2 hy) hd
  rw [SharedLemmasB.isRenormalizedValue_cube_iff hE hd ht]
  refine ⟨fun hx => ?_, key x⟩
  have h : HasEdgeColouredIn d (isProjective (WeightModuleB r)) := by
    obtain ⟨-, -, -, V, hV, T, hT, -⟩ := hx
    obtain ⟨y, hy, a, ha, hI⟩ := (TypicalValue.hasEdge_iff_of_equivalent hT
      (I := fun P => Projective P)).1 ⟨_, List.mem_cons_self, (V, true), by
        simp [Canon.SlicedTangle.Slice.tgt, Canon.SlicedTangle.Generator.tgt], hV⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [Canon.SlicedTangle.Slice.src_mapColours, Canon.SlicedTangle.Slice.tgt_mapColours,
      ← List.map_append] at ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    exact ⟨z, hz, a, ha', (CGP.Bridge.projective_toOtherObj_iff _).1 hI⟩
  obtain ⟨V, hV, T, hT⟩ := Canon.RenormalizedInvariant.exists_isCuttingPresentation d h
  have hy := (⟨V, hV, T, hT, rfl⟩ : Canon.IsRenormalizedValue ℂ (isProjective (WeightModuleB r))
    (fun P hP => t ⟨P, hP⟩) d _)
  rwa [Canon.eq_of_isProjectiveRenormalizedValue_of_equivalent (.refl _) hx (key _ hy)]

/-- **Renormalised values of graphs in space.**  The values of a graph in space that reads the
ribbon diagram `Λ` of the cube are the values `F'(Λ)`. -/
theorem hasValue_iff (h : IsReading G (drawing Λ).graph) (x : ℂ) :
    G.HasValue x ↔ CGP.IsRenormalizedValue r Λ x := by
  constructor
  · rintro ⟨G', d', hG, hd', hx⟩
    obtain ⟨d, rfl⟩ := (CGP.Bridge.transfer r).exists_mapDiagram_eq
      (CGP.Bridge.moduleEquiv r).bijective (s := []) (t := []) d'
    obtain ⟨E, hE, hd⟩ := exists_isPresentedBy h hG hd'
    exact (isProjectiveRenormalizedValue_iff hE hd x).1 hx
  · intro hx
    obtain ⟨G', d', hG, hd'⟩ := Canon.Skein.RibbonLevel.exists_isIsotopic_isDrawing G
    obtain ⟨d, rfl⟩ := (CGP.Bridge.transfer r).exists_mapDiagram_eq
      (CGP.Bridge.moduleEquiv r).bijective (s := []) (t := []) d'
    obtain ⟨E, hE, hd⟩ := exists_isPresentedBy h hG hd'
    exact ⟨G', _, hG, hd', (isProjectiveRenormalizedValue_iff hE hd x).2 hx⟩

/-- **The value of a graph in space.**  Let a graph in space read the ribbon diagram `Λ` of the
cube.  Its value is the value `F'(Λ)`, and zero if there is none. -/
theorem value_eq_iff (h : IsReading G (drawing Λ).graph) (x : ℂ) :
    G.value = x ↔
      CGP.IsRenormalizedValue r Λ x ∨ x = 0 ∧ ∀ y, ¬ CGP.IsRenormalizedValue r Λ y := by
  simp_rw [← hasValue_iff h]
  by_cases hG : ∃ y, G.HasValue y
  · obtain ⟨y, hy⟩ := hG
    refine ⟨fun e => Or.inl ?_, ?_⟩
    · rwa [← e, hy.value_eq]
    · rintro (hx | ⟨-, h0⟩)
      exacts [hx.value_eq, (h0 y hy).elim]
  · rw [SpaceRibbonGraph.value, dif_neg hG]
    push Not at hG
    exact ⟨fun e => Or.inr ⟨e.symm, hG⟩, fun hx => (hx.resolve_left (hG x)).1.symm⟩

end Published3.Links.SpaceGraph

end
