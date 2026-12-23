import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Comparisons of coherent sections along identities

The comparison of a coherent section along an identity is isomorphic to an identity, in a way that
is compatible with the composition of comparisons and with 1-morphisms.

## Main definitions

* `TwoDiagram.Section.unitIso`: the isomorphism.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr)

/-- The exchange law; the objects between the 2-morphisms need only agree up to an equality. -/
theorem exchange_of_eq {B : Type u} [Bicategory.{w, v} B] {a b b' c : B} (h : b = b')
    {f f' : a ⟶ b} {g g' : b' ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    left f (cell θ) * right g' (cell η) = right g (cell η) * left f' (cell θ) := by
  subst h; exact exchange η θ

/-- Whiskering by an equivalence on the left is injective. -/
theorem IsCell.eq_of_left {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f g : b ⟶ c}
    {x y : Cells B} (hx : IsCell (arr f) (arr g) x) (hy : IsCell (arr f) (arr g) y) {q : a ⟶ b}
    (hq : Bicategory.IsEquivalence q) (h : Cells.left q x = Cells.left q y) :
    x = y := by
  obtain ⟨θ, rfl⟩ := hx.exists_hom
  obtain ⟨η, rfl⟩ := hy.exists_hom
  rw [left_cell, left_cell] at h
  exact congrArg cell (whiskerLeft_injective hq (cell_injective h))

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

theorem heq_act₂_id {p : P} {a b : D.cat p} {f g : a ⟶ b} (η : f ⟶ g) :
    GrayCategories.cell (D.act₂ (𝟙 p) η) = GrayCategories.cell η :=
  GrayCategories.cell_functor (D.onObj_id p a) (D.onObj_id p b) (D.fn_id p a b) η

theorem arr_act_id {p : P} {a b : D.cat p} (f : a ⟶ b) : arr (D.act (𝟙 p) f) = arr f := by
  have h := heq_act₂_id (𝟙 f)
  rwa [act₂_id] at h

namespace Section

variable (x : D.Section) {p q : P}

theorem isEquivalence_act_map_id (p : P) : Bicategory.IsEquivalence (D.act (𝟙 p) (x.map (𝟙 p))) :=
  isEquivalence_map (D.fn (𝟙 p)) (x.isEquivalence (𝟙 p))

variable (p) in
/-- The comparison along an identity is trivial. -/
noncomputable def unitIso : x.map (𝟙 p) ≅ eqToHom (D.onObj_id p (x.obj p)) :=
  have := isEquivalence_precomp (x.isEquivalence_act_map_id p) (x.obj p)
  (precomp _ (D.act (𝟙 p) (x.map (𝟙 p)))).preimageIso (castIso rfl
    (by change arr (_ ≫ eqToHom _) = _
        rw [arr_comp_eqToHom, arr_act_id, arr_eqToHom_comp]
        exact x.arr_map_congr (Category.comp_id _).symm) (x.comp (𝟙 p) (𝟙 p)))

theorem left_unitIso : left (x.map (𝟙 p)) (cell (x.unitIso p).hom) =
    cell (x.comp (𝟙 p) (𝟙 p)).hom := by
  have := isEquivalence_precomp (x.isEquivalence_act_map_id p) (x.obj p)
  rw [← left_arr (arr_act_id (x.map (𝟙 p))), left_cell]
  exact (congrArg cell ((precomp _ (D.act (𝟙 p) (x.map (𝟙 p)))).map_preimage _)).trans
    (cell_castIso _ _ _)

theorem cell_comp_id (u : q ⟶ p) :
    cell (x.comp u (𝟙 p)).hom = left (x.map u) (cell (x.unitIso p).hom) := by
  have h := x.assoc u (𝟙 p) (𝟙 p)
  have e := exchange_of_eq (D.onObj_id p (x.obj p)).symm (x.comp u (𝟙 p)).hom (x.unitIso p).hom
  rw [cell_of_cell (heq_act₂_id _), cell_of_cell (x.cell_comp_congr (Category.comp_id u) rfl),
    cell_of_cell (x.cell_comp_congr rfl (Category.comp_id (𝟙 p))), left_arr (arr_act_id _),
    left_arr (arr_act_id _), ← left_unitIso] at h
  rw [(isUnit_cell _).mul_right_cancel h, left_comp_apply, left_arr (arr_act_id _),
    right_arr (arr_eqToHom _), right_id_cell, left_eqToHom_comp,
    left_arr (x.arr_map_congr (Category.comp_id u))] at e
  exact (((isUnit_cell (x.unitIso p)).map _).map _).mul_left_cancel e

theorem cell_id_comp (u : p ⟶ q) :
    cell (x.comp (𝟙 p) u).hom = right (x.map u) (cell (D.act₂ u (x.unitIso p).hom)) := by
  have h := x.assoc (𝟙 p) (𝟙 p) u
  have e := congrArg (mapFun (D.fn u)) (x.left_unitIso (p := p))
  rw [← left_arr (arr_act_id (x.map (𝟙 p))), mapFun_fn_left, mapFun_fn_cell] at e
  rw [cell_of_cell (x.cell_comp_congr (Category.comp_id (𝟙 p)) rfl),
    cell_of_cell (x.cell_comp_congr rfl (Category.id_comp u)), ← e, ← left_right_apply] at h
  refine (IsCell.eq_of_left ((isCell_cell (D.act₂ u (x.unitIso p).hom)).right (x.map u))
    ((isCell_cell (x.comp (𝟙 p) u).hom).congr rfl ?_)
      (isEquivalence_map (D.fn u) (x.isEquivalence_act_map_id p))
      ((isUnit_cell _).mul_right_cancel h)).symm
  rw [arr_eqToHom_comp, act_eqToHom, arr_eqToHom_comp]
  exact x.arr_map_congr (Category.id_comp u)

variable {x} {y : D.Section}

/-- The triviality of comparisons along identities is compatible with 1-morphisms. -/
theorem Hom.cell_unitIso (f : x ⟶ y) (p : P) : left (f.app p) (cell (y.unitIso p).hom) =
    cell (f.naturality (𝟙 p)).hom * right (f.app p) (cell (x.unitIso p).hom) := by
  have h := f.comp (𝟙 p) (𝟙 p)
  have e := exchange_of_eq (D.onObj_id p (y.obj p)).symm (f.naturality (𝟙 p)).hom (y.unitIso p).hom
  have h₁ : left (D.act (𝟙 p) (f.app p)) = left (f.app p) := left_arr (arr_act_id _)
  have h₂ : left (D.act (𝟙 p) (D.act (𝟙 p) (f.app p))) = left (f.app p) :=
    (left_arr (arr_act_id _)).trans h₁
  rw [cell_comp_id, cell_comp_id, cell_of_cell (f.cell_naturality_congr (Category.comp_id (𝟙 p))),
    cell_of_cell (heq_act₂_id _), h₂, left_arr (arr_act_id _)] at h
  rw [left_comp_apply, left_comp_apply, h₁, right_arr (arr_eqToHom _), right_id_cell, h,
    mul_assoc, ← left_right_apply, ← map_mul] at e
  have e' := ((isUnit_cell (f.naturality (𝟙 p))).map _).mul_left_cancel e
  rw [← left_arr (arr_act_id (x.map (𝟙 p))), ← h₁] at e'
  rw [← h₁]
  refine (IsCell.eq_of_left ((isCell_cell (f.naturality (𝟙 p)).hom).mul
    ((isCell_cell (x.unitIso p).hom).right (f.app p))) (((isCell_cell (y.unitIso p).hom).left
      (D.act (𝟙 p) (f.app p))).congr rfl ?_) (x.isEquivalence_act_map_id p) e').symm
  rw [arr_comp_eqToHom, arr_eqToHom_comp, arr_act_id]

end Section

end TwoDiagram

end FurtherProofs.CoherentSections
