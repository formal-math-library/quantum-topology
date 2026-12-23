import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Ends

/-!
# Coherence of squares between coherent sections

## Main definitions

* `TwoDiagram.PreHom`: families of 1-morphisms with squares that need not be coherent;
* `TwoDiagram.PreHom.IsCoherent`: the squares are coherent.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

theorem cell_hom_inv {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    cell e.hom * cell e.inv = 1 := by
  rw [← cell_comp, Iso.hom_inv_id, cell_id]

theorem cell_inv_hom {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    cell e.inv * cell e.hom = 1 := by
  rw [← cell_comp, Iso.inv_hom_id, cell_id]

namespace TwoDiagram

/-- A family of 1-morphisms between coherent sections with squares that need not be coherent. -/
structure PreHom (x y : D.Section) where
  /-- The 1-morphisms. -/
  app (p : P) : x.obj p ⟶ y.obj p
  /-- They commute with the comparisons. -/
  naturality {p q : P} (u : p ⟶ q) : D.act u (app p) ≫ y.map u ≅ x.map u ≫ app q

namespace PreHom

variable {x y z : D.Section}

/-- The squares compose. -/
def IsCoherent (f : PreHom x y) : Prop :=
  ∀ ⦃p q r : P⦄ (u : p ⟶ q) (v : q ⟶ r),
    left (D.act v (D.act u (f.app p))) (cell (y.comp u v).hom) *
        cell (f.naturality (u ≫ v)).hom =
      right (y.map v) (cell (D.act₂ v (f.naturality u).hom)) *
        left (D.act v (x.map u)) (cell (f.naturality v).hom) *
          right (f.app r) (cell (x.comp u v).hom)

/-- The 1-morphism of coherent sections of coherent squares. -/
def toHom (f : PreHom x y) (h : f.IsCoherent) : x ⟶ y where
  app := f.app
  naturality := f.naturality
  comp u v := h u v

/-- Squares that are isomorphic to coherent ones are coherent. -/
theorem isCoherent_of_iso (f : PreHom x y) (h : x ⟶ y) (i : ∀ p, f.app p ≅ h.app p)
    (hi : ∀ {p q : P} (u : p ⟶ q), right (y.map u) (cell (D.act₂ u (i p).hom)) *
      cell (h.naturality u).hom = cell (f.naturality u).hom * left (x.map u) (cell (i q).hom)) :
    f.IsCoherent := by
  intro p q r u v
  refine mul_right_cancel_of (c := left (x.map (u ≫ v)) (cell (i r).hom))
    (d := left (x.map (u ≫ v)) (cell (i r).inv)) (by rw [← map_mul, cell_hom_inv, map_one]) ?_
  have e₁ := exchange (D.act₂ v (D.act₂ u (i p).hom)) (y.comp u v).hom
  have e₂ := exchange (x.comp u v).hom (i r).hom
  have e₃ := congrArg (mapFun (D.fn v)) (hi u)
  have e₄ := h.comp u v
  rw [map_mul, map_mul, mapFun_fn_left, mapFun_fn_right, mapFun_fn_cell, mapFun_fn_cell] at e₃
  rw [right_eqToHom_comp, right_comp_apply] at e₁
  rw [left_eqToHom_comp, left_comp_apply] at e₂
  rw [mul_assoc, ← hi, cell_act₂, mul_mul_eq e₁, e₄, mul_assoc _ _ (left (x.map (u ≫ v)) _), ← e₂,
    mul_assoc, mul_assoc, ← mul_assoc (right _ _), ← map_mul, e₃, map_mul, mul_assoc,
    ← left_right_apply, ← mul_assoc (left _ _), ← map_mul, hi, map_mul, mul_assoc]

/-- The composite with a 1-morphism of coherent sections. -/
def comp (g : PreHom x y) (f : y ⟶ z) : PreHom x z where
  app p := g.app p ≫ f.app p
  naturality {p q} u :=
    whiskerRightIso (eqToIso (D.act_comp u _ _)) (z.map u) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (D.act u (g.app p)) (f.naturality u) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (g.naturality u) (f.app q) ≪≫ α_ _ _ _

theorem cell_comp (g : PreHom x y) (f : y ⟶ z) {p q : P} (u : p ⟶ q) :
    cell ((g.comp f).naturality u).hom = left (D.act u (g.app p)) (cell (f.naturality u).hom) *
      right (f.app q) (cell (g.naturality u).hom) := by
  simp only [comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
    Iso.symm_hom, Cells.cell_comp, cell_associator_hom, cell_associator_inv, eqToHom_whiskerRight,
    cell_eqToHom, one_mul, mul_one, left_cell, right_cell]

theorem cell_act₂_comp (g : PreHom x y) (f : y ⟶ z) {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    cell (D.act₂ v ((g.comp f).naturality u).hom) =
      left (D.act v (D.act u (g.app p))) (cell (D.act₂ v (f.naturality u).hom)) *
        right (D.act v (f.app q)) (cell (D.act₂ v (g.naturality u).hom)) := by
  rw [← mapFun_fn_cell, cell_comp, map_mul, mapFun_fn_left, mapFun_fn_right]

/-- If a composite is coherent then the first factor is so after whiskering with the second. -/
theorem right_coherence (g : PreHom x y) (f : y ⟶ z) (h : (g.comp f).IsCoherent) {p q r : P}
    (u : p ⟶ q) (v : q ⟶ r) :
    right (f.app r) (left (D.act v (D.act u (g.app p))) (cell (y.comp u v).hom) *
        cell (g.naturality (u ≫ v)).hom) =
      right (f.app r) (right (y.map v) (cell (D.act₂ v (g.naturality u).hom)) *
        left (D.act v (x.map u)) (cell (g.naturality v).hom) *
          right (g.app r) (cell (x.comp u v).hom)) := by
  refine mul_left_cancel_of (c := left (D.act v (D.act u (g.app p)))
      (right (z.map v) (cell (D.act₂ v (f.naturality u).hom)) *
        left (D.act v (y.map u)) (cell (f.naturality v).hom)))
    (d := left (D.act v (D.act u (g.app p)))
      (left (D.act v (y.map u)) (cell (f.naturality v).inv) *
        right (z.map v) (cell (D.act₂ v (f.naturality u).inv)))) ?_ ?_
  · rw [← map_mul, mul_assoc, ← mul_assoc (right _ _), ← map_mul, ← mapFun_fn_cell,
      ← mapFun_fn_cell, ← map_mul, cell_inv_hom, map_one, map_one, one_mul, ← map_mul,
      cell_inv_hom, map_one, map_one]
  · have e := h u v
    have e₁ := congrArg (left (D.act v (D.act u (g.app p)))) (f.comp u v)
    have e₂ := exchange (D.act₂ v (g.naturality u).hom) (f.naturality v).hom
    have e₃ : (g.comp f).app p = g.app p ≫ f.app p := rfl
    have e₄ : (g.comp f).app r = g.app r ≫ f.app r := rfl
    rw [cell_comp, cell_comp, cell_act₂_comp, e₃, e₄] at e
    simp only [act_comp, left_comp_apply, right_comp_apply, map_mul, mul_assoc, left_act,
      left_right_apply] at e e₁ e₂ ⊢
    rw [mul_mul_eq e₂, ← e]
    simpa only [mul_assoc] using
      (congrArg (fun t => t * right (f.app r) (cell (g.naturality (u ≫ v)).hom)) e₁).symm

end PreHom

end TwoDiagram

end FurtherProofs.CoherentSections
