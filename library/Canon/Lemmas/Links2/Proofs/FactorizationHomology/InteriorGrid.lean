import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CutBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxes

/-!
# Interior boxes are grids

The families of boxes in the cutting intervals of a bordism whose ends lie inside the intervals and
which have gaps between them are the grids subordinate to the intervals: the two categories are
isomorphic.

## Main results

* `Published2.Links.FactorizationHomology.ofInterior`: the functor from interior boxes to grids.
* `Published2.Links.FactorizationHomology.ofInterior_toCutBoxes`: as boxes these grids are the
  interior boxes again.
* `Published2.Links.FactorizationHomology.isInterior_toCutBoxes`,
  `Published2.Links.FactorizationHomology.lift_toCutBoxes_ofInterior`: the boxes of every grid are
  interior, and the grid is the grid of its boxes.
-/

universe w

open CategoryTheory Opposite InfinityCat
open Canon (MultiSimplex)
open Canon.Bordism (IntervalGrid CutBoxes point₀)
open _root_.FactorizationHomology (Grid)
open HigherCat.Bridge (overUp)

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}
  {I : IntervalGrid (fun i ↦ (K i).len) 0}
  (ha : ∀ d j, a d j = (I d).lo j point₀) (hb : ∀ d j, b d j = (I d).hi j point₀)

/-- Interior boxes in the cutting intervals, as a grid. -/
def ofInterior :
    (CutBoxes.IsInterior (k := (K : MultiSimplex n)) (I := I)).FullSubcategory ⥤
      Grid.{w} K a b where
  obj X := ⟨⟨(overUp K).obj (Over.mk X.obj.over), X.obj.left, X.obj.right⟩, fun d l =>
    ⟨(ha d _).trans_lt (X.property.1 d l), (X.obj.left_mem d l).2.trans_eq (hb d _).symm,
      (ha d _).trans_lt (X.obj.right_mem d l).1, (X.property.2.1 d l).trans_eq (hb d _).symm,
      X.obj.left_lt_right d l⟩, X.property.2.2⟩
  map f := ⟨(overUp K).map (Over.homMk f.hom.1 f.hom.2.1), fun d l l' h =>
    f.hom.2.2 d l l'
      ((_root_.FactorizationHomology.Iterated.cutIndex_eq_succ_iff_covers _ _ _).1 h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Interior boxes are the boxes of their grid. -/
theorem ofInterior_toCutBoxes :
    ofInterior.{w} ha hb ⋙ Grid.toCutBoxes I ha hb =
      (CutBoxes.IsInterior (k := (K : MultiSimplex n)) (I := I)).ι :=
  rfl

/-- The boxes of a grid are interior. -/
theorem isInterior_toCutBoxes (g : Grid.{w} K a b) :
    CutBoxes.IsInterior ((Grid.toCutBoxes I ha hb).obj g) :=
  ⟨fun d l => (ha d _).symm.trans_lt (g.2.1 d l).1,
    fun d l => (g.2.1 d l).2.2.2.1.trans_eq (hb d _), g.2.2⟩

/-- Every grid is the grid of its boxes. -/
theorem lift_toCutBoxes_ofInterior :
    ObjectProperty.lift _ (Grid.toCutBoxes I ha hb) (isInterior_toCutBoxes ha hb) ⋙
      ofInterior ha hb = 𝟭 (Grid.{w} K a b) :=
  rfl

end Published2.Links.FactorizationHomology
