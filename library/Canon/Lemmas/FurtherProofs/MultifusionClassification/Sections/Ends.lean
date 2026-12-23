import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Linear

/-!
# Elements of the universal monoid that are 2-morphisms

Products of elements of the universal monoid of a bicategory whose ends fit together are
2-morphisms again. So equations between them can be checked after whiskering by an equivalence or
after applying a faithful strict 2-functor.

## Main definitions

* `IsCell S T x`: the element `x` is a 2-morphism from `S` to `T`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (arr arr_comp cell_eq_iff)

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' : B}

/-- The elements of the universal monoid that are 2-morphisms between two 1-morphisms. -/
def IsCell (S T : GrayCategories.Cells B) (x : Cells B) : Prop :=
  ∃ (a b : B) (f g : a ⟶ b) (θ : f ⟶ g), arr f = S ∧ arr g = T ∧ cell θ = x

theorem isCell_cell {f g : a ⟶ b} (θ : f ⟶ g) : IsCell (arr f) (arr g) (cell θ) :=
  ⟨a, b, f, g, θ, rfl, rfl, rfl⟩

theorem IsCell.exists_hom {f g : a ⟶ b} {x : Cells B} (h : IsCell (arr f) (arr g) x) :
    ∃ θ : f ⟶ g, cell θ = x := by
  obtain ⟨a', b', f', g', θ, hf, hg, rfl⟩ := h
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 hf
  obtain rfl := eq_of_heq h
  obtain rfl := GrayCategories.dom_eq hg
  exact ⟨θ, rfl⟩

theorem IsCell.mul {S T U : GrayCategories.Cells B} {x y : Cells B} (h : IsCell S T x)
    (h' : IsCell T U y) : IsCell S U (x * y) := by
  obtain ⟨a, b, f, g, θ, rfl, rfl, rfl⟩ := h
  obtain ⟨a', b', f', g', θ', hf, rfl, rfl⟩ := h'
  obtain ⟨rfl, rfl, h, -⟩ := cell_eq_iff.1 hf
  obtain rfl := eq_of_heq h
  exact ⟨_, _, _, _, θ ≫ θ', rfl, rfl, cell_comp _ _⟩

theorem IsCell.trans {S T T' U : GrayCategories.Cells B} {x y : Cells B} (h : IsCell S T x)
    (e : T = T') (h' : IsCell T' U y) : IsCell S U (x * y) :=
  h.mul (e ▸ h')

theorem IsCell.congr {S S' T T' : GrayCategories.Cells B} {x : Cells B} (h : IsCell S T x)
    (e : S = S') (e' : T = T') : IsCell S' T' x :=
  e ▸ e' ▸ h

theorem IsCell.left {g h : b ⟶ c} {x : Cells B} (f : a ⟶ b) (hx : IsCell (arr g) (arr h) x) :
    IsCell (arr (f ≫ g)) (arr (f ≫ h)) (left f x) := by
  obtain ⟨θ, rfl⟩ := hx.exists_hom
  rw [left_cell]
  exact isCell_cell _

theorem IsCell.right {f g : a ⟶ b} {x : Cells B} (h : b ⟶ c) (hx : IsCell (arr f) (arr g) x) :
    IsCell (arr (f ≫ h)) (arr (g ≫ h)) (right h x) := by
  obtain ⟨θ, rfl⟩ := hx.exists_hom
  rw [right_cell]
  exact isCell_cell _

/-- Whiskering by an equivalence on the right is injective. -/
theorem IsCell.eq_of_right {f g : a ⟶ b} {x y : Cells B} (hx : IsCell (arr f) (arr g) x)
    (hy : IsCell (arr f) (arr g) y) {q : b ⟶ c} (hq : Bicategory.IsEquivalence q)
    (h : Cells.right q x = Cells.right q y) : x = y := by
  obtain ⟨θ, rfl⟩ := hx.exists_hom
  obtain ⟨η, rfl⟩ := hy.exists_hom
  rw [right_cell, right_cell] at h
  exact congrArg cell (whiskerRight_injective hq (cell_injective h))

/-- Strict 2-functors that are faithful on 2-morphisms are injective. -/
theorem IsCell.eq_of_mapFun {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C}
    (Φ : LinearTwoFun B C F) {a b : B} [(Φ.map a b).Faithful] {f g : a ⟶ b} {x y : Cells B}
    (hx : IsCell (arr f) (arr g) x) (hy : IsCell (arr f) (arr g) y)
    (h : mapFun Φ x = mapFun Φ y) : x = y := by
  obtain ⟨θ, rfl⟩ := hx.exists_hom
  obtain ⟨η, rfl⟩ := hy.exists_hom
  exact congrArg cell ((Φ.map a b).map_injective (cell_injective h))

end FurtherProofs.CoherentSections
