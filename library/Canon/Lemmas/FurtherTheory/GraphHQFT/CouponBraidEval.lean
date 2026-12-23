/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid

/-!
# The value of a coloured braid with coupons

A coloured braid with coupons on one page is a coloured `G`-graph in the strip, and the functor of
coloured `G`-graphs has a morphism for it.  The objects of the rows of strands are the products of
their colours, and along these identifications the morphism is the value of the braid.

## Main results

* `FurtherTheory.GraphHQFT.eval_comp_strandRowIsoOf_eq_couponBraidHom`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C] {ι : Type} {d : ι → G} {V : ι → C}
  (hV : ∀ a, S.grading.component (d a) (V a))

omit [PivotalCategoryB C] in
/-- A third name for a row of strands. -/
theorem strandRowIsoOf_trans {r r' r'' : List (G × ι)} (e : r = r') (e' : r' = r'') :
    (strandRowIsoOf hV (e.trans e')).hom =
      (strandRowIsoOf hV e).hom ≫ eqToHom (congrArg (rowObj S V) e') := by
  subst e'
  exact (Category.comp_id _).symm

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))

/-- **The value of a coloured braid with coupons** is the morphism of the functor of coloured
`G`-graphs for the page of the coupons with the braid on top of it. -/
theorem eval_comp_strandRowIsoOf_eq_couponBraidHom {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (page : List (Fin m ⊕ (G × ι))) (label : Fin n → G × ι)
    (h : pageLabels inputs page = List.ofFn label) (h' : topLabels outputs d w page = List.ofFn label)
    (e : pageRow inputs (fun _ => 1) page = List.ofFn label)
    (e' : wordRow d w (pageRow outputs (fun _ => 1) page) = List.ofFn label) :
    ((pageDiagram hV f (fun _ => 1) page).comp (wordDiagram hV w _)).eval ≫
        (strandRowIsoOf hV e').hom =
      (strandRowIsoOf hV e).hom ≫ couponBraidHom hV f w page label h h' := by
  have q := (layerBottom_eq outputs (fun _ => 1) page).symm.trans (layerBottom_one page)
  have hp := eval_pageDiagram hV f (fun _ => 1) page
  have hq := strandRowIsoOf_trans hV (layerBottom_eq outputs (fun _ => 1) page).symm
    (layerBottom_one page)
  have ht := strandRowIsoOf_trans hV (layerTop_eq inputs (fun _ => 1) page).symm
    ((layerTop_one page).trans h)
  have hw := strandRowIsoOf_trans hV (congrArg (wordRow d w) q) h'
  refine (comp_square (a := (strandRowIsoOf hV e).hom) (b := (strandRowIsoOf hV q).hom)
    (f' := eqToHom (congrArg _ h.symm) ≫ pageHom f page)
    (g' := wordHom S d V hV w _ ≫ eqToHom (congrArg (rowObj S V) h')) ?_ ?_).trans ?_
  · rw [hq, reassoc_of% hp, layerHom_one, ht]
    simp
  · rw [hw, ← Category.assoc, eval_wordDiagramOf, Category.assoc]
  · rw [Category.assoc]
    rfl

end FurtherTheory.GraphHQFT
