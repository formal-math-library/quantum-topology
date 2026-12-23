import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Restrict
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Restrictions along functors that are joined by a natural transformation

## Main definitions

* `TwoDiagram.Section.shift`: the comparisons of a coherent section along a natural transformation,
  between its restrictions;
* `TwoDiagram.Section.shiftIso`: they commute with 1-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {P Q : Type u} [SmallCategory P] [SmallCategory Q]
  {D : TwoDiagram.{w, u} k P}

theorem mul_eq_of_mul_eq {M : Type*} [Monoid M] {a b c c' m n r r' r'' r₁ s t t' : M}
    (e₁ : r * m = a * s) (e₂ : r₁ * m = b * n) (e₃ : r'' * t = c * n) (hr : r' * r₁ = 1)
    (hc : c' * c = 1) (ht : t * t' = 1) : a * (s * t') = r * r' * (b * c') * r'' := by
  have hn : n = c' * (r'' * t) := by rw [e₃, ← mul_assoc, hc, one_mul]
  have hm : m = r' * (b * (c' * (r'' * t))) := by rw [← hn, ← e₂, ← mul_assoc, hr, one_mul]
  rw [← mul_assoc, ← e₁, hm]
  simp only [mul_assoc, ht, mul_one]

namespace TwoDiagram.Section

variable (x : D.Section)

/-- The comparisons along a commutative square. -/
def square {p q p' q' : P} {a : p ⟶ q} {v : q ⟶ q'} {u : p ⟶ p'} {b : p' ⟶ q'}
    (h : a ≫ v = u ≫ b) : D.act v (x.map a) ≫ x.map v ≅
      eqToHom (by rw [← D.onObj_comp, ← D.onObj_comp, h]) ≫ D.act b (x.map u) ≫ x.map b :=
  x.comp a v ≪≫ castIso
    (by rw [arr_eqToHom_comp, arr_eqToHom_comp]; exact x.arr_map_congr h)
    (by rw [arr_eqToHom_comp]) (x.comp u b).symm

theorem cell_square {p q p' q' : P} {a : p ⟶ q} {v : q ⟶ q'} {u : p ⟶ p'} {b : p' ⟶ q'}
    (h : a ≫ v = u ≫ b) :
    cell (x.square h).hom = cell (x.comp a v).hom * cell (x.comp u b).inv := by
  rw [square, Iso.trans_hom, cell_comp, cell_castIso, Iso.symm_hom]

theorem cell_square_congr {p q p' q' : P} {a : p ⟶ q} {v v' : q ⟶ q'} {u u' : p ⟶ p'}
    {b : p' ⟶ q'} (hv : v = v') (hu : u = u') (h : a ≫ v = u ≫ b) (h' : a ≫ v' = u' ≫ b) :
    cell (x.square h).hom = cell (x.square h').hom := by
  subst hv hu; rfl

/-- The comparisons along commutative squares compose. -/
theorem cell_square_comp {p q p' q' p'' q'' : P} {a : p ⟶ q} {b : p' ⟶ q'} {c : p'' ⟶ q''}
    {u : p ⟶ p'} {u' : q ⟶ q'} {v : p' ⟶ p''} {v' : q' ⟶ q''} (h : a ≫ u' = u ≫ b)
    (h' : b ≫ v' = v ≫ c) (h'' : a ≫ u' ≫ v' = (u ≫ v) ≫ c) :
    left (D.act v' (D.act u' (x.map a))) (cell (x.comp u' v').hom) * cell (x.square h'').hom =
      right (x.map v') (cell (D.act₂ v' (x.square h).hom)) *
        left (D.act v' (D.act b (x.map u))) (cell (x.square h').hom) *
          right (x.map c) (cell (D.act₂ c (x.comp u v).hom)) := by
  have e₁ := x.assoc a u' v'
  have e₂ := x.assoc u b v'
  have e₃ := x.assoc u v c
  have e₄ : cell (x.comp (a ≫ u') v').hom = cell (x.comp (u ≫ b) v').hom :=
    cell_of_cell (x.cell_comp_congr h rfl)
  have e₅ : cell (x.comp u (b ≫ v')).hom = cell (x.comp u (v ≫ c)).hom :=
    cell_of_cell (x.cell_comp_congr rfl h')
  have e₆ : left (D.act v' (D.act b (x.map u))) = left (D.act c (D.act v (x.map u))) := by
    rw [← left_act, ← left_act, h']
  rw [e₄] at e₁
  rw [e₅, e₆] at e₂
  rw [← mapFun_fn_cell, cell_square, cell_square, cell_square, map_mul, map_mul, map_mul, e₆]
  exact mul_eq_of_mul_eq e₁ e₂ e₃
    (by rw [← map_mul, ← mapFun_fn_cell D v' (x.comp u b).hom, ← map_mul, cell_inv_hom, map_one,
      map_one]) (by rw [← map_mul, cell_inv_hom, map_one]) (cell_hom_inv _)

theorem mul_eq_of_mul_eq_mul {M : Type*} [Monoid M] {a b b' c d d' f m n r t : M}
    (e₁ : a * m = r * (f * c)) (e₂ : b * m = t * (n * d)) (hb : b' * b = 1) (hd : d * d' = 1) :
    r * (f * (c * d')) = a * b' * t * n := by
  have hm : m = b' * (t * (n * d)) := by rw [← e₂, ← mul_assoc, hb, one_mul]
  rw [← mul_assoc f, ← mul_assoc r, ← e₁, hm]
  simp only [mul_assoc, hd, mul_one]

/-- The squares of a 1-morphism are compatible with the comparisons along commutative squares. -/
theorem Hom.cell_square {x y : D.Section} (f : x ⟶ y) {p q p' q' : P} {a : p ⟶ q} {v : q ⟶ q'}
    {u : p ⟶ p'} {b : p' ⟶ q'} (h : a ≫ v = u ≫ b) :
    right (y.map v) (cell (D.act₂ v (f.naturality a).hom)) *
        (left (D.act v (x.map a)) (cell (f.naturality v).hom) *
          right (f.app q') (cell (x.square h).hom)) =
      left (D.act v (D.act a (f.app p))) (cell (y.square h).hom) *
        right (y.map b) (cell (D.act₂ b (f.naturality u).hom)) *
          left (D.act b (x.map u)) (cell (f.naturality b).hom) := by
  have e₁ := f.comp a v
  have e₂ := f.comp u b
  have e₃ : left (D.act v (D.act a (f.app p))) = left (D.act b (D.act u (f.app p))) := by
    rw [← left_act, ← left_act, h]
  have e₄ : cell (f.naturality (a ≫ v)).hom = cell (f.naturality (u ≫ b)).hom :=
    cell_of_cell (f.cell_naturality_congr h)
  rw [mul_assoc, e₃, e₄] at e₁
  rw [mul_assoc] at e₂
  rw [Section.cell_square, Section.cell_square, map_mul, map_mul, e₃]
  exact mul_eq_of_mul_eq_mul e₁ e₂ (by rw [← map_mul, cell_inv_hom, map_one])
    (by rw [← map_mul, cell_hom_inv, map_one])

section

variable {r s : Q ⥤ P} (α : r ⟶ s) {q q' q'' : Q}

theorem arr_pull_map (s : Q ⥤ P) (u : q ⟶ q') :
    arr (((D.pull s).push x).map u) = arr (x.map (s.map u)) :=
  (D.pull s).arr_pushMap x u

theorem arr_along_map (u : q ⟶ q') : arr (((D.along α).push ((D.pull r).push x)).map u) =
    arr (D.act (α.app q') (x.map (r.map u))) :=
  ((D.along α).arr_pushMap _ u).trans (arr_act_congr D (α.app q') (x.arr_pull_map r u))

theorem cell_pull_comp (s : Q ⥤ P) (u : q ⟶ q') (v : q' ⟶ q'') :
    cell (((D.pull s).push x).comp u v).hom = cell (x.comp (s.map u) (s.map v)).hom :=
  (D.pull s).cell_pushComp x u v

theorem cell_along_comp (u : q ⟶ q') (v : q' ⟶ q'') :
    cell (((D.along α).push ((D.pull r).push x)).comp u v).hom =
      cell (D.act₂ (α.app q'') (x.comp (r.map u) (r.map v)).hom) :=
  ((D.along α).cell_pushComp _ u v).trans
    (congrArg (mapFun (D.fn (α.app q''))) (x.cell_pull_comp r u v))

/-- The square of the comparisons along a natural transformation. -/
def shiftSquare (u : q ⟶ q') :
    (D.restrict s).act u (x.map (α.app q)) ≫ ((D.pull s).push x).map u ≅
      ((D.along α).push ((D.pull r).push x)).map u ≫ x.map (α.app q') :=
  castIso (by rw [arr_comp, arr_comp, arr_pull_map]; rfl)
    (by rw [arr_comp, arr_along_map, arr_eqToHom_comp, arr_comp]) (x.square (α.naturality u).symm)

theorem heq_shiftSquare (u : q ⟶ q') : GrayCategories.cell (x.shiftSquare α u).hom =
    GrayCategories.cell (x.square (α.naturality u).symm).hom :=
  castIso_heq _ _ _

/-- The comparisons along a natural transformation. -/
def shift : (D.along α).push ((D.pull r).push x) ⟶ (D.pull s).push x where
  app q := x.map (α.app q)
  naturality u := x.shiftSquare α u
  comp {q q' q''} u v := by
    have h₀ : α.app q ≫ s.map u ≫ s.map v = (r.map u ≫ r.map v) ≫ α.app q'' := by
      rw [← s.map_comp, ← r.map_comp, α.naturality]
    have h := x.cell_square_comp (α.naturality u).symm (α.naturality v).symm h₀
    have h₁ : cell (x.shiftSquare α (u ≫ v)).hom = cell (x.square h₀).hom :=
      (cell_of_cell (x.heq_shiftSquare α (u ≫ v))).trans
        (x.cell_square_congr (s.map_comp u v) (r.map_comp u v) _ _)
    have h₂ : cell ((D.restrict s).act₂ v (x.shiftSquare α u).hom) =
        cell (D.act₂ (s.map v) (x.square (α.naturality u).symm).hom) :=
      cell_of_cell (cell_act₂_congr D (s.map v) (x.heq_shiftSquare α u))
    have h₃ : left ((D.restrict s).act v (((D.along α).push ((D.pull r).push x)).map u)) =
        left (D.act (s.map v) (D.act (α.app q') (x.map (r.map u)))) :=
      left_arr (arr_act_congr D (s.map v) (x.arr_along_map α u))
    rw [h₁, h₂, h₃, cell_pull_comp, cell_along_comp, cell_of_cell (x.heq_shiftSquare α v),
      right_arr (x.arr_pull_map s v)]
    exact h

/-- The comparisons along a natural transformation commute with 1-morphisms. -/
def shiftIso {x y : D.Section} (f : x ⟶ y) :
    (D.along α).pushHom ((D.pull r).pushHom f) ≫ y.shift α ≅ x.shift α ≫ (D.pull s).pushHom f :=
  isoOfCells (fun q => f.naturality (α.app q)) fun {q q'} u => by
    have h := f.cell_square (α.naturality u).symm
    have h₁ : cell (((D.pull s).pushHom f).naturality u).hom =
        cell (f.naturality (s.map u)).hom := (D.pull s).cell_pushSquare f u
    have h₂ : cell (((D.along α).pushHom ((D.pull r).pushHom f)).naturality u).hom =
        cell (D.act₂ (α.app q') (f.naturality (r.map u)).hom) :=
      ((D.along α).cell_pushSquare _ u).trans
        (congrArg (mapFun (D.fn (α.app q'))) ((D.pull r).cell_pushSquare f u))
    have h₃ := Hom.cell_comp₁ (x.shift α) ((D.pull s).pushHom f) u
    have h₄ := Hom.cell_comp₁ ((D.along α).pushHom ((D.pull r).pushHom f)) (y.shift α) u
    rw [h₁] at h₃
    rw [h₂] at h₄
    refine (congrArg₂ (fun a b => a * b) (DFunLike.congr_fun (right_arr (y.arr_pull_map s u)) _)
      (h₃.trans (congrArg (fun a => _ * right _ a) (cell_of_cell (x.heq_shiftSquare α u))))).trans
      (h.trans (congrArg₂ (fun a b => a * b) (h₄.trans (congrArg (fun a => left _ a * _)
        (cell_of_cell (y.heq_shiftSquare α u)))).symm ?_))
    exact DFunLike.congr_fun (left_arr (x.arr_along_map α u)).symm _

end

end TwoDiagram.Section

end FurtherProofs.CoherentSections
