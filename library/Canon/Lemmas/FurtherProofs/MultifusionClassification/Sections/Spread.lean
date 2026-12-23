import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Shift

/-!
# Comparison of coherent sections with constant ones

## Main definitions

* `TwoDiagram.Section.spread`: the comparisons of a coherent section with the constant section of
  its value at an object;
* `TwoDiagram.Section.spreadIso`: they commute with 1-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]
  {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

/-- The cone from the value of a diagram at an object with morphisms to the values of a functor. -/
@[reducible]
def coneAlong (D : TwoDiagram.{w, u} k P) {p : P} {s : Q ⥤ P} (a : (Functor.const Q).obj p ⟶ s) :
    Cone (D.cat p) (D.restrict s) where
  onObj q := D.onObj (a.app q)
  fn q := D.fn (a.app q)
  natural {q q'} u _ _ _ _ η := (D.heq_act₂_comp (a.app q) (s.map u) η).symm.trans
    (D.heq_act₂_congr ((a.naturality u).symm.trans (Category.id_comp (a.app q'))) η)

namespace Section

variable (x : D.Section) {p : P} {s : Q ⥤ P} (a : (Functor.const Q).obj p ⟶ s) {q q' q'' : Q}

include a in
theorem app_comp_map (u : q ⟶ q') : a.app q ≫ s.map u = a.app q' :=
  (a.naturality u).symm.trans (Category.id_comp (a.app q'))

/-- The square of the comparisons with a constant section. -/
def spreadSquare (u : q ⟶ q') :
    (D.restrict s).act u (x.map (a.app q)) ≫ ((D.pull s).push x).map u ≅
      ((D.coneAlong a).const (x.obj p)).map u ≫ x.map (a.app q') :=
  castIso (by rw [arr_comp, arr_comp, arr_pull_map]; rfl)
    (by rw [arr_eqToHom_comp, arr_eqToHom_comp]; exact x.arr_map_congr (app_comp_map a u).symm)
    (x.comp (a.app q) (s.map u))

theorem heq_spreadSquare (u : q ⟶ q') : GrayCategories.cell (x.spreadSquare a u).hom =
    GrayCategories.cell (x.comp (a.app q) (s.map u)).hom :=
  castIso_heq _ _ _

/-- The comparisons with a constant section. -/
def spread : (D.coneAlong a).const (x.obj p) ⟶ (D.pull s).push x where
  app q := x.map (a.app q)
  naturality u := x.spreadSquare a u
  comp {q q' q''} u v := by
    have h := x.assoc (a.app q) (s.map u) (s.map v)
    have h₁ : cell (x.spreadSquare a (u ≫ v)).hom =
        cell (x.comp (a.app q) (s.map u ≫ s.map v)).hom :=
      (cell_of_cell (x.heq_spreadSquare a (u ≫ v))).trans
        (cell_of_cell (x.cell_comp_congr rfl (s.map_comp u v)))
    have h₂ : cell ((D.restrict s).act₂ v (x.spreadSquare a u).hom) =
        cell (D.act₂ (s.map v) (x.comp (a.app q) (s.map u)).hom) :=
      cell_of_cell (cell_act₂_congr D (s.map v) (x.heq_spreadSquare a u))
    have h₃ : left ((D.restrict s).act v (((D.coneAlong a).const (x.obj p)).map u))
        (cell (x.spreadSquare a v).hom) = cell (x.comp (a.app q ≫ s.map u) (s.map v)).hom := by
      rw [act_eqToHom, left_eqToHom_cell]
      exact (cell_of_cell (x.heq_spreadSquare a v)).trans
        (cell_of_cell (x.cell_comp_congr (app_comp_map a u).symm rfl))
    rw [h₁, h₂, h₃, (D.coneAlong a).cell_const_comp, map_one, mul_one, cell_pull_comp,
      right_arr (x.arr_pull_map s v)]
    exact h.symm

/-- The comparisons with constant sections commute with 1-morphisms. -/
def spreadIso {x y : D.Section} (f : x ⟶ y) :
    (D.coneAlong a).constHom (f.app p) ≫ y.spread a ≅ x.spread a ≫ (D.pull s).pushHom f :=
  isoOfCells (fun q => f.naturality (a.app q)) fun {q q'} u => by
    have h := f.comp (a.app q) (s.map u)
    have h₁ : cell (((D.pull s).pushHom f).naturality u).hom =
        cell (f.naturality (s.map u)).hom := (D.pull s).cell_pushSquare f u
    have h₂ := Hom.cell_comp₁ (x.spread a) ((D.pull s).pushHom f) u
    have h₃ := Hom.cell_comp₁ ((D.coneAlong a).constHom (f.app p)) (y.spread a) u
    rw [h₁] at h₂
    rw [(D.coneAlong a).cell_constHom, map_one, mul_one] at h₃
    rw [mul_assoc] at h
    refine (congrArg₂ (fun a b => a * b) (DFunLike.congr_fun (right_arr (y.arr_pull_map s u)) _)
      (h₂.trans (congrArg (fun a => _ * right _ a) (cell_of_cell (x.heq_spreadSquare a u))))).trans
      (h.symm.trans (congrArg₂ (fun a b => a * b) (h₃.trans (congrArg (fun a => left _ a)
        (cell_of_cell (y.heq_spreadSquare a u)))).symm ?_))
    rw [left_eqToHom_cell]
    exact cell_of_cell (f.cell_naturality_congr (app_comp_map a u))

end Section

end TwoDiagram

end FurtherProofs.CoherentSections
