/-
Framed tangles beside strands, as framed tangles in an embedded cube.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.PointRows
import Canon.Lemmas.FurtherTheory.HomflySkein.TensorCube

/-!
# Framed tangles beside strands

Framed tangles placed beside one set of vertical strands agree outside an embedded cube, and inside
it they are the given framed tangles.

## Main statements

* `FurtherTheory.HomflySkein.isInserted_draw`: framed tangles beside strands are in a cube.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TangleB

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

variable {n : ℕ} {u w : List Bool}

/-- **Parts beside strands are parts in a cube.** Framed tangles that consist of vertical strands
and of a part beside them agree outside an embedded cube, and inside it they are these parts. -/
theorem isInserted_draw (p : List Bool) (t : Fin n → (FT.of u ⟶ FT.of w)) :
    IsInserted t fun i => draw (u := p ++ u) (w := p ++ w) (FT.of p ◁ t i) := by
  have hends : ∀ v, RibbonDiagramB.ends ((pointRow p).tensor (pointRow v)) =
      (p ++ v).map (Prod.mk ⟨⟨⟩⟩) := fun v => by
    rw [RibbonDiagramB.ends, ends_pointRow, ends_pointRow, List.map_append]
  obtain ⟨F, hF⟩ := exists_drawing (𝟙 (FT.of p))
  choose E hE using fun i => exists_drawing (t i)
  choose H hH using fun i => F.exists_isTensor (E i)
  obtain ⟨S, hS⟩ : ∃ S : Diagram (row (p ++ u)) ((row p).tensor (row u)),
      IsDrawing (𝟙 (FT.of (p ++ u))) S := exists_isDrawing_boundary _ (ends_pointRow _) (hends u)
  obtain ⟨T, hT⟩ : ∃ T : Diagram ((row p).tensor (row w)) (row (p ++ w)),
      IsDrawing (𝟙 (FT.of (p ++ w))) T := exists_isDrawing_boundary _ (hends w) (ends_pointRow _)
  have hc : ∀ v, ((row p).tensor (row v)).IsCentred := fun v =>
    (isCentred_row p).tensor (isCentred_row v)
  have hH' : ∀ i, IsDrawing (u := p ++ u) (w := p ++ w) (FT.of p ◁ t i) (H i) := fun i =>
    (id_tensorHom (FT.of p) (t i)) ▸ hF.tensor (hE i) (hH i)
  obtain ⟨ε, hε⟩ := exists_isCubePicture_of_isTensor hH
  have h : IsInserted t fun i => PointTangle.mk (H i) (hH' i).1 :=
    ⟨H, fun i => (hH' i).1, rfl, ε, _, _, E, isCentred_row u, isCentred_row w, hE, hε⟩
  have e : (fun i => draw (u := p ++ u) (w := p ++ w) (FT.of p ◁ t i)) = fun i =>
      (PointTangle.mk S hS.1).comp ((PointTangle.mk (H i) (hH' i).1).comp
        (PointTangle.mk T hT.1)) := funext fun i => by
    obtain ⟨K, hK⟩ := (H i).exists_isStack T
    obtain ⟨L, hL⟩ := S.exists_isStack K
    have := hS.comp (isCentred_row _) (hc u) (isCentred_row _)
      ((hH' i).comp (hc u) (hc w) (isCentred_row _) hT hK) hL
    rw [Category.comp_id, Category.id_comp] at this
    rw [PointTangle.mk_comp_mk hK, PointTangle.mk_comp_mk hL, this.mk_eq]
  exact e ▸ (h.comp_right _).comp_left _

end FurtherTheory.HomflySkein

end
