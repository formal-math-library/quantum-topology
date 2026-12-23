import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cast

/-!
# Equality of coherent sections and their morphisms
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram.Section

/-- Coherent sections with the same comparisons are equal. -/
theorem ext_arr {x y : D.Section} (h : ∀ {p q : P} (u : p ⟶ q), arr (x.map u) = arr (y.map u))
    (h' : ∀ {p q r : P} (u : p ⟶ q) (v : q ⟶ r), cell (x.comp u v).hom = cell (y.comp u v).hom) :
    x = y := by
  obtain ⟨x, x', _, x₂, _⟩ := x
  obtain ⟨y, y', _, y₂, _⟩ := y
  obtain rfl : x = y := funext fun p => (cell_eq_iff.1 (h (𝟙 p))).2.1
  obtain rfl : @x' = @y' := by
    funext p q u
    exact GrayCategories.dom_eq (h u)
  obtain rfl : @x₂ = @y₂ := by
    funext p q r u v
    exact Iso.ext (cell_injective (h' u v))
  rfl

variable {x y x' y' : D.Section}

/-- 1-morphisms of coherent sections with the same components and squares are equal. -/
theorem arr_ext {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : ∀ p, arr (f.app p) = arr (f'.app p))
    (h' : ∀ {p q : P} (u : p ⟶ q), cell (f.naturality u).hom = cell (f'.naturality u).hom) :
    arr f = arr f' := by
  subst hx hy
  exact congrArg arr (hom_ext (fun p => GrayCategories.dom_eq (h p)) h')

/-- 2-morphisms of coherent sections with the same ends and components are equal. -/
theorem cell_ext {f g : x ⟶ y} {f' g' : x' ⟶ y'} {η : f ⟶ g} {η' : f' ⟶ g'} (hf : arr f = arr f')
    (hg : arr g = arr g') (h : ∀ p, cell (η.app p) = cell (η'.app p)) :
    GrayCategories.cell η = GrayCategories.cell η' := by
  obtain ⟨rfl, rfl, hf, -⟩ := cell_eq_iff.1 hf
  obtain rfl := eq_of_heq hf
  obtain rfl := GrayCategories.dom_eq hg
  exact congrArg _ (hom₂_ext fun p => cell_injective (h p))

/-- A 2-morphism of coherent sections with trivial components is trivial. -/
theorem cell_eq_arr {f g : x ⟶ y} {η : f ⟶ g}
    (h : ∀ p, GrayCategories.cell (η.app p) = arr (g.app p)) : GrayCategories.cell η = arr g := by
  have e (p : P) : f.app p = g.app p := GrayCategories.dom_eq (h p)
  have e₁ (p : P) : cell (η.app p) = 1 := (cell_of_cell (h p)).trans (cell_id _)
  have e₂ {p q : P} (u : p ⟶ q) : cell (D.act₂ u (η.app p)) = 1 :=
    (cell_of_cell (cell_act₂_congr D u (h p))).trans (by rw [act₂_id, cell_id])
  obtain rfl : f = g := hom_ext e fun u => by
    have h := η.cell_naturality u
    rw [e₁, e₂, map_one, map_one, one_mul, mul_one] at h
    exact h.symm
  exact congrArg _ (hom₂_ext fun p => cell_injective ((e₁ p).trans (cell_id _).symm))

end TwoDiagram.Section

end FurtherProofs.CoherentSections
