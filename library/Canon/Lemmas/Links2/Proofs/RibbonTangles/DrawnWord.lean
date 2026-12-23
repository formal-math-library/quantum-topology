/-
Official ribbon graphs read as words of slices.
-/
import Canon.Lemmas.Links2.Proofs.RibbonTangles.Closing

/-!
# Words of ribbon graphs

The category of sliced diagrams is strict, so the class of an official ribbon graph in it is the
class of a word of slices, and this word is found expression by expression: composites are
concatenations, in juxtapositions the words stand beside parallel strands, and rebracketings
disappear.

## Main definitions and results

* `Published2.Links.RibbonTangles.IsDrawnBy`: a word of slices draws a ribbon graph.
* `Published2.Links.RibbonTangles.IsDrawnBy.isotopicB`: ribbon graphs with one word are isotopic.
* `Published2.Links.RibbonTangles.isDrawnBy_graph`: the official ribbon graph of a sliced diagram is
  drawn by the slices of the diagram.
-/

universe w' w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.RibbonTangles

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB RibbonDiagramB.OtherBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)} {v w : List (Slice C (BracketedColour C))}

/-- The word `w` of slices draws the ribbon graph `T`. -/
def IsDrawnBy (T : RibbonDiagramB C X Y) (w : List (Slice C (BracketedColour C))) : Prop :=
  ∃ d, rowsReading.value T = homMk d ∧ d.slices = w

/-- The word of a ribbon graph runs between the ends of the graph. -/
theorem IsDrawnBy.isPath {T : RibbonDiagramB C X Y} (hT : IsDrawnBy T w) :
    IsPath (ends X) w (ends Y) := by
  obtain ⟨d, -, rfl⟩ := hT
  rw [← ends_lineRow (K := BracketedColour C) X, ← ends_lineRow (K := BracketedColour C) Y]
  exact d.isPath

/-- The word of a composite. -/
theorem IsDrawnBy.comp {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C Y Z} (hS : IsDrawnBy S v)
    (hT : IsDrawnBy T w) : IsDrawnBy (S.comp T) (v ++ w) := by
  obtain ⟨d, hd, rfl⟩ := hS
  obtain ⟨e, he, rfl⟩ := hT
  exact ⟨d.comp e, (congrArg₂ (· ≫ ·) hd he).trans (homMk_comp d e), rfl⟩

/-- The word of a juxtaposition. -/
theorem IsDrawnBy.tensor {S : RibbonDiagramB C X Y} {T : RibbonDiagramB C X' Y'}
    (hS : IsDrawnBy S v) (hT : IsDrawnBy T w) : IsDrawnBy (S.tensor T)
      (v.map (Slice.whisker · [] (ends X')) ++ w.map (Slice.whisker · (ends Y) [])) := by
  obtain ⟨d, hd, rfl⟩ := hS
  obtain ⟨e, he, rfl⟩ := hT
  refine ⟨d.tensor e, (congrArg₂ (· ⊗ₘ ·) hd he).trans (tensorHom_homMk d e), ?_⟩
  rw [← ends_lineRow (K := BracketedColour C) X', ← ends_lineRow (K := BracketedColour C) Y]
  rfl

/-- Isotopic words draw the same ribbon graphs. -/
theorem IsDrawnBy.congr {T : RibbonDiagramB C X Y} (hT : IsDrawnBy T v)
    (h : WordIsotopic (ends X) (ends Y) v w) : IsDrawnBy T w := by
  obtain ⟨d, hd, rfl⟩ := hT
  have h' := h.cast (ends_lineRow (K := BracketedColour C) X).symm
    (ends_lineRow (K := BracketedColour C) Y).symm
  exact ⟨⟨w, h'.isPath_right⟩, hd.trans (homMk_eq_of_wordIsotopic h'), rfl⟩

/-- **Ribbon graphs with one word are isotopic.** -/
theorem IsDrawnBy.isotopicB {T T' : RibbonDiagramB C X Y} (h : IsDrawnBy T w)
    (h' : IsDrawnBy T' w) : IsotopicB T T' := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', e⟩ := h'
  exact isotopicB_of_rowsValue_eq (hd.trans ((homMk_eq_of_slices e.symm).trans hd'.symm))

/-- Parallel strands have no slices. -/
theorem isDrawnBy_id (X : FreeMonoidalCategory (C × Bool)) : IsDrawnBy (RibbonDiagramB.id X) [] :=
  ⟨_, id_eq_homMk _, rfl⟩

/-- Rebracketings have no slices. -/
theorem isDrawnBy_struct (q : X ⟶ Y) : IsDrawnBy (RibbonDiagramB.struct q) [] := by
  obtain ⟨h, hq⟩ := exists_project_eq_eqToHom (K := BracketedColour C) q
  exact ⟨_, hq.trans (eqToHom_eq_homMk h), rfl⟩

/-- A row of strands over another one. -/
theorem isDrawnBy_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
    IsDrawnBy (RibbonDiagramB.crossing X Y) (braidWord true (ends X) (ends Y)) :=
  ⟨crossingDiagram true (lineRow X) (lineRow Y), rfl, by
    rw [← ends_lineRow (K := BracketedColour C) X, ← ends_lineRow (K := BracketedColour C) Y]
    rfl⟩

/-- The official minimum under a strand of any direction. -/
theorem isDrawnBy_nestedCup : ∀ a : C × Bool, IsDrawnBy (nestedCup (.of a)) [⟨[], .cup a, []⟩]
  | (V, false) => ⟨_, value_nestedCup V, rfl⟩
  | (_, true) => ⟨_, rfl, rfl⟩

/-- The official maximum over a strand of any direction and the strand on its right. -/
theorem isDrawnBy_cap : ∀ a : C × Bool,
    IsDrawnBy (((RibbonDiagramB.twist (.of a)).tensor (RibbonDiagramB.id (dualRow (.of a)))).comp
      ((RibbonDiagramB.crossing (.of a) (dualRow (.of a))).comp (nestedCap (.of a))))
        [⟨[], .cap a, []⟩]
  | (V, false) => ⟨_, value_cap_down V, rfl⟩
  | (V, true) => ⟨_, value_cap_up V, rfl⟩

/-- The official ribbon graph of a sliced diagram is drawn by the slices of the diagram in the new
colours. -/
theorem isDrawnBy_graph {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
    (F : κ → C) (G : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      BracketedColour C (s.map (Prod.map F _root_.id)) (t.map (Prod.map F _root_.id)))
    {s t : List (TangleEnd κ)} (hX : ends X = s.map (Prod.map F _root_.id))
    (hY : ends Y = t.map (Prod.map F _root_.id)) (T : SlicedTangle κ Coupon s t) :
    IsDrawnBy (graph F G hX hY T) (T.slices.map (Slice.mapColours F G)) := by
  have h := rowsValue_graph F G hX hY T
  rw [eqToHom_eq_homMk, eqToHom_eq_homMk, homMk_comp, homMk_comp] at h
  exact ⟨_, h, List.append_nil _⟩

end Published2.Links.RibbonTangles
