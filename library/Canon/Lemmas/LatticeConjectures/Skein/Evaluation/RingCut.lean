/-
The relation that cuts a strand and its probe by a ring.
-/
import Canon.Lemmas.LatticeConjectures.Skein.CenterAlgebra.KirbyRing
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.SurgeredRibbon.Encircled

/-!
# The cut by a Kirby ring, and values of parts in boxes

In a modular category the loops of all colours round two parallel strands of opposite
directions, weighted by the dimensions, vanish as expressions unless the two colours agree, and
are then a multiple of the cut of the strands. A diagram between rows is deformed into the
drawing of an expression of the same value, so the parts in boxes may be given by diagrams.

## Main results

* `LatticeConjectures.Skein.eval_encircled`: the value of a row encircled by a loop.
* `LatticeConjectures.Skein.sum_eval_encircled_pair`: the cut of two strands of one colour.
* `LatticeConjectures.Skein.sum_eval_encircled_pair_eq_zero`: strands of different colours.
* `LatticeConjectures.Skein.exists_drawn_eval_eq`: diagrams in boxes are expressions.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB TensorCat

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The value of a row encircled by a loop is the encircling of the object of the row. -/
theorem eval_encircled (θ : 𝟭 C ≅ 𝟭 C) (X : FreeMonoidalCategory (C × Bool)) (b : C) :
    eval θ (encircled X (FreeMonoidalCategory.of (b, true)) (FreeMonoidalCategory.of (b, false))
        (RibbonDiagramB.cup b) (RibbonDiagramB.twist _) (RibbonDiagramB.cap b)) =
      @Pivotal.encircle C _ _ _ b bᘁ _ (twistedPairing θ b) (obj X) := by
  simp only [encircled, eval_comp, eval_tensor, eval_struct, eval_id, eval_cup, eval_cap,
    eval_crossing, eval_twist, project_map_associator_hom, project_map_associator_inv,
    project_map_rightUnitor_hom, project_map_rightUnitor_inv, id_tensorHom, tensorHom_id]
  erw [id_tensorHom]
  rfl

section Cut

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- The loops of all colours round two strands of one simple colour and opposite directions are
`dim C / d` times the evaluation of the two followed by their coevaluation. -/
theorem sum_eval_encircled_pair (hC : IsModular k θ) (a : C) [Simple a] :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        eval θ (encircled (((FreeMonoidalCategory.of (a, true)).tensor
          (FreeMonoidalCategory.of (a, false)))) (FreeMonoidalCategory.of (b.out, true))
          (FreeMonoidalCategory.of (b.out, false)) (RibbonDiagramB.cup b.out)
          (RibbonDiagramB.twist _) (RibbonDiagramB.cap b.out)) =
      (premodularDim k θ / ribbonScalarDim k θ a) •
        ((@ExactPairing.evaluation C _ _ (aᘁ : C) a (twistedPairing θ a)) ≫ η_ a (aᘁ : C)) := by
  simp only [eval_encircled]
  exact sum_smul_encircle_tensor_rightDual hC a

/-- The loops of all colours round two strands of non-isomorphic simple colours and opposite
directions add up to zero. -/
theorem sum_eval_encircled_pair_eq_zero (hC : IsModular k θ) (a a' : C) [Simple a] [Simple a']
    (h : IsEmpty (a ≅ a')) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out •
        eval θ (encircled (((FreeMonoidalCategory.of (a, true)).tensor
          (FreeMonoidalCategory.of (a', false)))) (FreeMonoidalCategory.of (b.out, true))
          (FreeMonoidalCategory.of (b.out, false)) (RibbonDiagramB.cup b.out)
          (RibbonDiagramB.twist _) (RibbonDiagramB.cap b.out)) = 0 := by
  simp only [eval_encircled]
  exact sum_smul_encircle_tensor_rightDual_eq_zero hC a a' h

end Cut

variable [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Every diagram between rows is deformed into the drawing of an expression whose value is the
value of the diagram. -/
theorem exists_drawn_eval_eq (hθ : IsRibbon θ) {X Y : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (boundary X) (boundary Y)) (hX : (boundary X).IsCentred)
    (hY : (boundary Y).IsCentred) :
    ∃ (D : RibbonDiagramB C X Y) (E : Diagram (boundary X) (boundary Y)),
      E.figure = figure D ∧ T.IsDeformableTo E ∧
        T.presentedVal hθ hX hY = (rowEval X).hom ≫ eval θ D ≫ (rowEval Y).inv := by
  obtain ⟨D, E, hE, hdef⟩ := T.exists_isDeformableTo_drawn
  exact ⟨D, E, hE, hdef, (hdef.presentedVal_eq hθ hX hY).trans
    (hasValue_presentedVal hθ D E hE)⟩

end LatticeConjectures.Skein
