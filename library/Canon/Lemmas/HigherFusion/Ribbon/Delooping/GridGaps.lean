import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainEdges
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridMap
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridProducts
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Grids by their unit squares

A morphism of grids is determined by its values on the unit squares, and every family of values
on them extends.  So a morphism of a level of the grid diagram is a family of isomorphisms at the unit squares of
every position that commutes with the steps, and a level without a gap has exactly one morphism
between any two objects.

## Main definitions

* `HigherFusion.Grid.gap r s`: the object of `E` over a unit square.
* `HigherFusion.gridDiagram.value t h h'`: the object over a rectangle at a position.

## Main results

* `HigherFusion.gridDiagram.hom_ext_gap`, `HigherFusion.gridDiagram.existsUnique_hom_gap`.
* `HigherFusion.gridDiagram.nonempty_unique_hom`: levels without a gap.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherFusion

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

namespace Grid

variable {a a' b b' : SimplexCategory} {X Y : Grid E a b}

/-- The object over a unit square. -/
abbrev gap (r : Fin a.len) (s : Fin b.len) : Grid E a b ⥤ E :=
  value (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)

/-- Morphisms of grids with the same values on the unit squares agree. -/
theorem hom_ext_gap {f g : X ⟶ Y} (h : ∀ r s, (gap r s).map f = (gap r s).map g) : f = g :=
  letI := rowMonoidal E a
  Chain.hom_ext fun h' =>
    Chain.app_eq_of_edges (fun s => Chain.hom_ext fun h'' =>
      Chain.app_eq_of_edges (fun r => h r s) h'') h'

/-- Every family of values on the unit squares is that of a morphism of grids. -/
theorem exists_hom_gap (f : ∀ r s, (gap r s).obj X ⟶ (gap r s).obj Y) :
    ∃ g : X ⟶ Y, ∀ r s, (gap r s).map g = f r s := by
  let := rowMonoidal E a
  choose e he using fun s : Fin b.len => Chain.exists_hom_edges
    (X := X.obj (Fin.castSucc_le_succ s)) (Y := Y.obj (Fin.castSucc_le_succ s)) fun r => f r s
  obtain ⟨g, hg⟩ := Chain.exists_hom_edges (M := Chain E a) (X := X) (Y := Y) e
  exact ⟨g, fun r s => (congrArg (fun k : X.obj (Fin.castSucc_le_succ s) ⟶ _ =>
    k.app (Fin.castSucc_le_succ r)) (congrFun hg s)).trans (congrFun (he s) r)⟩

/-- Isomorphisms on the unit squares are those of an isomorphism of grids. -/
theorem exists_iso_gap (e : ∀ r s, (gap r s).obj X ≅ (gap r s).obj Y) :
    ∃ g : X ≅ Y, ∀ r s, (gap r s).map g.hom = (e r s).hom := by
  obtain ⟨g, hg⟩ := exists_hom_gap fun r s => (e r s).hom
  obtain ⟨g', hg'⟩ := exists_hom_gap fun r s => (e r s).inv
  exact ⟨⟨g, g',
    hom_ext_gap fun r s => ((gap r s).map_comp g g').trans ((congrArg₂ (fun u v => u ≫ v)
      (hg r s) (hg' r s)).trans ((e r s).hom_inv_id.trans ((gap r s).map_id X).symm)),
    hom_ext_gap fun r s => ((gap r s).map_comp g' g).trans ((congrArg₂ (fun u v => u ≫ v)
      (hg' r s) (hg r s)).trans ((e r s).inv_hom_id.trans ((gap r s).map_id Y).symm))⟩, hg⟩

end Grid

namespace gridDiagram

variable {k k' : (Fin 3 → SimplexCategory)ᵒᵖ}

/-- The object over a rectangle at a position. -/
def value (t : Fin ((k.unop 2).len + 1)) {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j)
    {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j') : ((gridDiagram E).obj k : Cat) ⥤ E :=
  Core.inclusion (Fin ((k.unop 2).len + 1) ⥤ Grid E (k.unop 0) (k.unop 1)) ⋙
    (CategoryTheory.evaluation _ _).obj t ⋙ Grid.value h h'

/-- The object over a unit square at a position. -/
abbrev gap (r : Fin (k.unop 0).len) (s : Fin (k.unop 1).len) (t : Fin ((k.unop 2).len + 1)) :
    ((gridDiagram E).obj k : Cat) ⥤ E :=
  value t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)

variable {x y : ((gridDiagram E).obj k : Cat)}

/-- The value of a step in the last direction. -/
def step (x : ((gridDiagram E).obj k : Cat)) (t : Fin (k.unop 2).len)
    {i j : Fin ((k.unop 0).len + 1)} (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)}
    (h' : i' ≤ j') : (value t.castSucc h h').obj x ⟶ (value t.succ h h').obj x :=
  (Grid.value h h').map (x.of.map (homOfLE (Fin.castSucc_le_succ t)))

/-- The values of a morphism commute with the steps. -/
theorem step_naturality (f : x ⟶ y) (t : Fin (k.unop 2).len) {i j : Fin ((k.unop 0).len + 1)}
    (h : i ≤ j) {i' j' : Fin ((k.unop 1).len + 1)} (h' : i' ≤ j') :
    step x t h h' ≫ (value t.succ h h').map f = (value t.castSucc h h').map f ≫ step y t h h' :=
  ((Grid.value h h').map_comp _ _).symm.trans
    ((congrArg (Grid.value h h').map (f.iso.hom.naturality _)).trans
      ((Grid.value h h').map_comp _ _))

/-- Morphisms with the same values at the unit squares of every position agree. -/
theorem hom_ext_gap {f g : x ⟶ y} (h : ∀ r s t, (gap r s t).map f = (gap r s t).map g) : f = g :=
  Core.hom_ext (NatTrans.ext (funext fun t => Grid.hom_ext_gap fun r s => h r s t))

/-- **Isomorphisms at the unit squares of every position that commute with the steps are those of
exactly one morphism.** -/
theorem existsUnique_hom_gap (e : ∀ r s t, (gap r s t).obj x ≅ (gap r s t).obj y)
    (w : ∀ r s (t : Fin (k.unop 2).len),
      step x t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s) ≫ (e r s t.succ).hom =
        (e r s t.castSucc).hom ≫ step y t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)) :
    ∃! f : x ⟶ y, ∀ r s t, (gap r s t).map f = (e r s t).hom := by
  choose g hg using fun t => Grid.exists_iso_gap (X := x.of.obj t) (Y := y.of.obj t)
    fun r s => e r s t
  refine ⟨⟨ComposableArrows.isoMk g fun t ht => Grid.hom_ext_gap fun r s => ?_⟩,
    fun r s t => hg t r s, fun f hf => hom_ext_gap fun r s t => (hf r s t).trans (hg t r s).symm⟩
  rw [Functor.map_comp, Functor.map_comp, hg, hg]
  exact w r s ⟨t, ht⟩

/-- **A level without a gap has exactly one morphism between any two objects.** -/
theorem nonempty_unique_hom (h : (k.unop 0).len = 0 ∨ (k.unop 1).len = 0) :
    Nonempty (Unique (x ⟶ y)) := by
  have : ∀ (r : Fin (k.unop 0).len) (_ : Fin (k.unop 1).len), False := fun r s =>
    h.elim (fun h₀ => (Fin.cast h₀ r).elim0) fun h₁ => (Fin.cast h₁ s).elim0
  obtain ⟨f, -⟩ := existsUnique_hom_gap (x := x) (y := y) (fun r s => (this r s).elim)
    fun r s => (this r s).elim
  exact ⟨{ default := f, uniq := fun g => hom_ext_gap fun r s => (this r s).elim }⟩

end gridDiagram

end HigherFusion
