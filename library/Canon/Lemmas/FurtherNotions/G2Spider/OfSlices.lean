/-
Morphisms of planar webs given by lists of slices.
-/
import Canon.Lemmas.Skein.Spider.G2.DoubleEdge

/-!
# Morphisms given by lists of slices

The morphism of a list of slices is defined for every list, and is zero when the slices do not fit,
so that equations can be rewritten without proofs that they do.

## Main definitions

* `FurtherNotions.G2Spider.ofSlices`: the morphism of a list of slices.

## Main results

* `FurtherNotions.G2Spider.ofSlices_of_script`: a script of isotopies keeps the morphism.
* `FurtherNotions.G2Spider.ofSlices_inside`: an equation holds inside further slices.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein PlanarWebSignature PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} [DecidableEq S.Colour]
  (rel : S.Relations K)

/-- The morphism of a list of slices, which is zero when they do not fit. -/
def ofSlices (w t : List S.Colour) (l : List S.Slice) : (⟨w⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩ :=
  if h : run w l = some t then ofWebClass (Quot.mk _ (webOf l h)) else 0

variable {rel} {w t x y m : List S.Colour} {a b p q : List S.Slice}

/-- The morphism of slices that fit. -/
theorem ofSlices_eq (h : run w a = some t) :
    ofSlices rel w t a = homMk (layerProd K (layersOf w a)) (prod_mem_cells (isWeb_layersOf h)) :=
  dif_pos h

/-- Slices above others. -/
theorem ofSlices_append (h : run w a = some m) :
    ofSlices rel w t (a ++ b) = ofSlices rel w m a ≫ ofSlices rel m t b := by
  have e : run w (a ++ b) = run m b := by rw [runs_append, h, Option.bind_some]
  by_cases hb : run m b = some t
  · rw [ofSlices_eq h, ofSlices_eq hb, ofSlices_eq (e.trans hb)]
    exact homMk_congr (by rw [layersOf_append h]; simp [layerProd])
  · rw [ofSlices, dif_neg (e ▸ hb), ofSlices, ofSlices, dif_neg hb, Limits.comp_zero]

/-- Slices between further strands. -/
theorem whisker_ofSlices (h : run x a = some y) (l r : List S.Colour) :
    ((⟨l⟩ : PlanarWebCategory S rel) ◁ ofSlices rel x y a) ▷ (⟨r⟩ : PlanarWebCategory S rel) =
      ofSlices rel (l ++ x ++ r) (l ++ y ++ r) (shift l.length a) := by
  rw [ofSlices_eq h, ofSlices_eq (runs_shift h l r)]
  have e := layersOf_shift l r (isWeb_layersOf h)
  rw [G2.slicesOf_layersOf h] at e
  refine homMk_congr ?_
  rw [whisk_whisk, e]
  exact whisk_prod l r _

/-- An equation between the morphisms of slices holds inside further slices. -/
theorem ofSlices_inside {c : K} {l r : List S.Colour} (ha : run x a = some y)
    (hb : run x b = some y) (e : ofSlices rel x y a = c • ofSlices rel x y b)
    (hp : run w p = some (l ++ x ++ r)) :
    ofSlices rel w t (p ++ shift l.length a ++ q) =
      c • ofSlices rel w t (p ++ shift l.length b ++ q) := by
  rw [List.append_assoc, List.append_assoc, ofSlices_append hp, ofSlices_append hp,
    ofSlices_append (runs_shift ha l r), ofSlices_append (runs_shift hb l r), ← whisker_ofSlices ha,
    ← whisker_ofSlices hb, e]
  simp

/-- What vanishes, vanishes inside further slices. -/
theorem ofSlices_inside_zero {l r : List S.Colour} (ha : run x a = some y)
    (e : ofSlices rel x y a = 0) (hp : run w p = some (l ++ x ++ r)) :
    ofSlices rel w t (p ++ shift l.length a ++ q) = 0 := by
  rw [List.append_assoc, ofSlices_append hp, ofSlices_append (runs_shift ha l r),
    ← whisker_ofSlices ha, e]
  simp

/-- A script of isotopies keeps the morphism. -/
theorem ofSlices_of_script [DecidableEq S.Vertex] (os : List (ℕ × S.Instr))
    (h : execScript w os a = some b) : ofSlices rel w t a = ofSlices rel w t b := by
  have i := SliceIso.of_execScript h
  unfold ofSlices
  split_ifs with ha hb hb
  · exact congrArg ofWebClass (i.class_eq ha hb)
  · exact absurd (i.runs_eq ▸ ha) hb
  · exact absurd (i.runs_eq.symm ▸ hb) ha
  · rfl

end FurtherNotions.G2Spider
