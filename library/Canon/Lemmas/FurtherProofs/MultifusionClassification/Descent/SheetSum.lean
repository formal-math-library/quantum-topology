import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Shift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Local
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Retract

/-!
# Sums over the sheets of a covering

## Main definitions

* `TwoDiagram.Sheets.ofCovering`: the sheets of a 1-morphism of coherent sections on a covering.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] (D : TwoDiagram.{w, u} k P)
  (Φ : P ⥤ Type u)

namespace TwoDiagram

section

variable {D Φ} {x y : D.Section} (f : (D.pull (CategoryOfElements.π Φ)).push x ⟶
  (D.pull (CategoryOfElements.π Φ)).push y)

/-- A 1-morphism of coherent sections on a covering at a point of a fibre. -/
def sheet {p : P} (s : Φ.obj p) : x.obj p ⟶ y.obj p := f.app (Φ.elementsMk p s)

/-- The square of a sheet. -/
def sheetSquare {p q : P} (u : p ⟶ q) {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t) :
    D.act u (sheet f s) ≫ y.map u ≅ x.map u ≫ sheet f t :=
  let w := CategoryOfElements.homMk (Φ.elementsMk p s) (Φ.elementsMk q t) u h
  castIso ((arr_comp _ _).trans ((congrArg (fun a => arr (D.act u (sheet f s)) * a)
      (y.arr_pull_map (CategoryOfElements.π Φ) w).symm).trans (arr_comp _ _).symm))
    ((arr_comp _ _).trans ((congrArg (fun a => a * arr (sheet f t))
      (x.arr_pull_map (CategoryOfElements.π Φ) w).symm).trans (arr_comp _ _).symm)) (f.naturality w)

theorem heq_sheetSquare {p q : P} (u : p ⟶ q) {s : Φ.obj p} {t : Φ.obj q} (h : Φ.map u s = t) :
    GrayCategories.cell (sheetSquare f u h).hom = GrayCategories.cell (f.naturality
      (CategoryOfElements.homMk (Φ.elementsMk p s) (Φ.elementsMk q t) u h)).hom :=
  castIso_heq _ _ _

theorem sheetSquare_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) {s : Φ.obj p} {t : Φ.obj q}
    {t' : Φ.obj r} (h : Φ.map u s = t) (h' : Φ.map v t = t') (h'' : Φ.map (u ≫ v) s = t') :
    left (D.act v (D.act u (sheet f s))) (cell (y.comp u v).hom) *
        cell (sheetSquare f (u ≫ v) h'').hom =
      right (y.map v) (cell (D.act₂ v (sheetSquare f u h).hom)) *
        left (D.act v (x.map u)) (cell (sheetSquare f v h').hom) *
          right (sheet f t') (cell (x.comp u v).hom) := by
  let w := CategoryOfElements.homMk (Φ.elementsMk p s) (Φ.elementsMk q t) u h
  let w' := CategoryOfElements.homMk (Φ.elementsMk q t) (Φ.elementsMk r t') v h'
  let π := CategoryOfElements.π Φ
  have h₁ : cell (sheetSquare f (u ≫ v) h'').hom = cell (f.naturality (w ≫ w')).hom :=
    cell_of_cell (heq_sheetSquare f (u ≫ v) h'')
  have h₂ : cell (D.act₂ v (sheetSquare f u h).hom) =
      cell ((D.restrict π).act₂ w' (f.naturality w).hom) :=
    cell_of_cell (cell_act₂_congr D v (heq_sheetSquare f u h))
  have h₃ : cell (sheetSquare f v h').hom = cell (f.naturality w').hom :=
    cell_of_cell (heq_sheetSquare f v h')
  refine (congrArg₂ (fun a b => left _ a * b) (y.cell_pull_comp π w w').symm h₁).trans
    ((f.comp w w').trans (congrArg₂ (fun a b => a * b) (congrArg₂ (fun a b => a * b) ?_ ?_) ?_))
  · exact (DFunLike.congr_fun (right_arr (y.arr_pull_map π w')) _).trans (congrArg _ h₂.symm)
  · exact (DFunLike.congr_fun (left_arr (arr_act_congr D v (x.arr_pull_map π w))) _).trans
      (congrArg _ h₃.symm)
  · exact congrArg _ (x.cell_pull_comp π w w')

theorem cell_sheetSquare_rfl {p q : P} (u : p ⟶ q) {s : Φ.obj p} {t : Φ.obj q}
    (h : Φ.map u s = t) :
    cell (sheetSquare f u (s := s) rfl).hom = cell (sheetSquare f u h).hom := by
  subst h; rfl

variable [∀ {p q : P} (u : p ⟶ q), IsIso (Φ.map u)]

/-- The sheets of a 1-morphism of coherent sections on a covering. -/
@[reducible]
noncomputable def Sheets.ofCovering : Sheets x y where
  index p := Φ.obj p
  perm u := (asIso (Φ.map u)).toEquiv
  perm_comp u v s := ConcreteCategory.congr_hom (Φ.map_comp u v) s
  app s := sheet f s
  naturality u _ := sheetSquare f u rfl
  comp u v s := by
    have e : Φ.map (u ≫ v) s = Φ.map v (Φ.map u s) :=
      ConcreteCategory.congr_hom (Φ.map_comp u v) s
    have h := sheetSquare_comp f u v rfl rfl e
    rw [← cell_sheetSquare_rfl f (u ≫ v) e] at h
    exact h

end

/-- The sum over the sheets of a 1-morphism of coherent sections on a finite covering. -/
theorem exists_hom_of_covering [∀ p, Finite (Φ.obj p)]
    [∀ {p q : P} (u : p ⟶ q), IsIso (Φ.map u)] (x y : D.Section)
    (h : ∀ p, HasFiniteBiproducts (x.obj p ⟶ y.obj p))
    (f : (D.pull (CategoryOfElements.π Φ)).push x ⟶
      (D.pull (CategoryOfElements.π Φ)).push y) :
    ∃ g : x ⟶ y, ∀ e : Φ.Elements, Nonempty (Retract (f.app e) (g.app e.1)) := by
  classical
  let S := Sheets.ofCovering f
  let _ (p : P) : Fintype (S.index p) := Fintype.ofFinite (Φ.obj p)
  let m {p : P} (s t : S.index p) : S.app s ⟶ S.app t :=
    if h : s = t then eqToHom (congrArg (fun s => S.app s) h) else 0
  have hm {p q : P} (u : p ⟶ q) (s t : S.index p) :
      D.act₂ u (m s t) ▷ y.map u ≫ (S.naturality u t).hom =
        (S.naturality u s).hom ≫ x.map u ◁ m (S.perm u s) (S.perm u t) := by
    by_cases h : s = t
    · subst h
      simp only [m, dif_pos, eqToHom_refl, act₂_id, id_whiskerRight, whiskerLeft_id,
        Category.id_comp, Category.comp_id]
    · simp only [m, dif_neg h, dif_neg ((S.perm u).injective.ne h), act₂_zero, zero_whiskerRight,
        whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  have T (p : P) : MatrixSplitting fun s t : S.index p => m s t := by
    have := h p
    exact ((hasBiproduct_iff_nonempty_matrixSplitting fun s : S.index p => S.app s).1
      inferInstance).some
  refine ⟨S.hom T hm, fun e => ⟨⟨(T e.1).ι e.2, (T e.1).π e.2, ?_⟩⟩⟩
  exact ((T e.1).ι_π e.2 e.2).trans (dif_pos rfl)

end TwoDiagram

end FurtherProofs.CoherentSections
