/-
The value of the empty graph of space.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.SpaceRelation
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value

/-!
# The value of the empty graph in space

The empty expression draws nothing, and the empty graph of space has its value.

## Main results

* `LatticeConjectures.Skein.spaceVal_void`: the value of the empty graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The empty expression draws nothing. -/
theorem image_figure_id_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M) :
    Figure.image I ψ
      (RibbonDiagramB.figure (RibbonDiagramB.id (C := C) FreeMonoidalCategory.unit)) = (∅, ∅) :=
  Prod.ext (image_eq_empty.2 (eq_empty_of_forall_notMem fun _ ⟨_, ha, _⟩ => ha))
    (eq_empty_of_forall_notMem fun _ ⟨_, hw, _⟩ => hw)

/-- **The empty graph has the value one.** -/
theorem spaceVal_void (hθ : TensorCat.IsRibbon θ) :
    spaceVal hθ (InManifold.void spaceManifoldOrientation : InManifold C _) =
      𝟙 (Boundary.empty : Boundary C).evalObj := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn
    (RibbonDiagramB.id (C := C) FreeMonoidalCategory.unit)
  have hs :
      IsStraightened D (InManifold.void spaceManifoldOrientation : InManifold C _).figure := by
    refine ⟨Prod.snd, isSpaceMotion_snd, fun x _ => ⟨x, mem_univ _, rfl⟩, ?_⟩
    rw [InManifold.void_figure]
    exact (congrArg (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) _) hD).trans (image_figure_id_unit _)
  rw [spaceVal_eq hθ hs]
  refine (RibbonDiagramB.hasValue_presentedVal hθ _ D hD).trans ?_
  exact (congrArg (fun f => CategoryStruct.comp _ f) (Category.id_comp _)).trans (Iso.hom_inv_id _)

end LatticeConjectures.Skein
