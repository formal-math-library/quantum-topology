import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Closures with a strand below

The closure of an expression in elementary graphs does not change when a straight strand is put
below the expression.

## Main definitions

* `RibbonDiagramB.Moves`: expressions whose drawings can be moved into each other.

## Main results

* `RibbonDiagramB.isPresentedBy_closure_id_comp`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe v u

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z W : FreeMonoidalCategory (C × Bool)}

/-- Some drawings of two expressions are isotopic. -/
def Moves (f g : RibbonDiagramB C X Y) : Prop :=
  ∃ D D' : Diagram (boundary X) (boundary Y), D.figure = f.figure ∧ D'.figure = g.figure ∧
    D.Isomorphic D'

/-- An expression moves into itself. -/
theorem Moves.refl (f : RibbonDiagramB C X Y) : Moves f f := by
  obtain ⟨D, hD⟩ := f.isDrawn
  exact ⟨D, D, hD, hD, Relation.EqvGen.refl D⟩

/-- Composites can be moved part by part. -/
theorem Moves.comp {f f' : RibbonDiagramB C X Y} {g g' : RibbonDiagramB C Y Z}
    (hf : Moves f f') (hg : Moves g g') : Moves (f.comp g) (f'.comp g') := by
  obtain ⟨F, F', hF, hF', h⟩ := hf
  obtain ⟨G, G', hG, hG', h'⟩ := hg
  obtain ⟨S, hS⟩ := F.exists_isStack G
  obtain ⟨S₁, hS₁⟩ := F'.exists_isStack G
  obtain ⟨S', hS'⟩ := F'.exists_isStack G'
  refine ⟨S, S', ?_, ?_, .trans _ _ _ (h.stack_left hS hS₁) (h'.stack_right hS₁ hS')⟩
  · rw [Prod.ext_iff, hS.1, hS.2, hF, hG]
    exact ⟨rfl, rfl⟩
  · rw [Prod.ext_iff, hS'.1, hS'.2, hF', hG']
    exact ⟨rfl, rfl⟩

/-- Juxtapositions can be moved part by part. -/
theorem Moves.tensor {f f' : RibbonDiagramB C X Y} {g g' : RibbonDiagramB C Z W}
    (hf : Moves f f') (hg : Moves g g') : Moves (f.tensor g) (f'.tensor g') := by
  obtain ⟨F, F', hF, hF', h⟩ := hf
  obtain ⟨G, G', hG, hG', h'⟩ := hg
  obtain ⟨S, hS⟩ := F.exists_isTensor G
  obtain ⟨S', hS'⟩ := F'.exists_isTensor G'
  refine ⟨S, S', (show S.figure = _ from hS).trans ?_, (show S'.figure = _ from hS').trans ?_,
    hS.isomorphic_congr h h' hS'⟩
  · rw [hF, hG]
    rfl
  · rw [hF', hG']
    rfl

/-- A straight strand below an expression can be shrunk. -/
theorem moves_id_comp (f : RibbonDiagramB C X Y) : Moves ((RibbonDiagramB.id X).comp f) f := by
  obtain ⟨E, hE⟩ := isDrawn_id (C := C) X
  obtain ⟨F, hF⟩ := f.isDrawn
  obtain ⟨S, hS⟩ := E.exists_isStack F
  refine ⟨S, F, ?_, hF, Diagram.isomorphic_of_cylinder_isStack E F S hE hS⟩
  rw [Prod.ext_iff, hS.1, hS.2, hE, hF]
  exact ⟨rfl, rfl⟩

/-- **The closure of an expression** is also presented with a strand below the expression. -/
theorem isPresentedBy_closure_id_comp {T : RibbonDiagramB C X X}
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hG : G.figure = T.closure.figure) :
    G.IsPresentedBy ((RibbonDiagramB.id X).comp T).closure := by
  obtain ⟨D, D', hD, hD', h⟩ := (Moves.refl (nestedCup X)).comp ((((moves_id_comp T).comp
    (.refl (RibbonDiagramB.twist X))).tensor (.refl (RibbonDiagramB.id (dualRow X)))).comp
      (.refl ((RibbonDiagramB.crossing X (dualRow X)).comp (nestedCap X))))
  exact ⟨D, hD, (h.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty).trans
    (Diagram.isDeformableTo_of_figure_eq (hD'.trans hG.symm))⟩

end RibbonDiagramB
