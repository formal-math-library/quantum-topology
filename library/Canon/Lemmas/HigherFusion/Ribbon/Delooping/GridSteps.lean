import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSplitting

/-!
# Diagrams of grids with given steps

Objects at the unit squares of every position and morphisms between those at adjacent positions
are those of a diagram of grids.

## Main results

* `HigherFusion.gridDiagram.exists_obj_steps`: the diagrams.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion.gridDiagram

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {k : (Fin 3 → SimplexCategory)ᵒᵖ}

/-- **Objects at the unit squares and morphisms between adjacent positions are those of a diagram
of grids.** -/
theorem exists_obj_steps
    (z : Fin (k.unop 0).len → Fin (k.unop 1).len → Fin ((k.unop 2).len + 1) → E)
    (f : ∀ r s (t : Fin (k.unop 2).len), z r s t.castSucc ⟶ z r s t.succ) :
    ∃ (x : ((gridDiagram E).obj k : Cat)) (e : ∀ r s t, (gap r s t).obj x ≅ z r s t),
      ∀ r s t, step x t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s) ≫ (e r s t.succ).hom =
        (e r s t.castSucc).hom ≫ f r s t := by
  choose Z hZ using fun t => Grid.exists_obj_gap (E := E) (a := k.unop 0) (b := k.unop 1)
    fun r s => z r s t
  choose g hg using fun t : Fin (k.unop 2).len =>
    Grid.exists_hom_gap (X := Z t.castSucc) (Y := Z t.succ) fun r s =>
      (hZ t.castSucc r s).some.hom ≫ f r s t ≫ (hZ t.succ r s).some.inv
  refine ⟨Core.mk (ComposableArrows.mkOfObjOfMapSucc Z g), fun r s t => (hZ t r s).some,
    fun r s t => ?_⟩
  have h := congrArg (Grid.gap r s).map
    (ComposableArrows.mkOfObjOfMapSucc_map_succ Z g t.1 t.2)
  refine (congrArg (· ≫ (hZ t.succ r s).some.hom) (h.trans (hg t r s))).trans ?_
  simp
  rfl

end HigherFusion.gridDiagram

end
