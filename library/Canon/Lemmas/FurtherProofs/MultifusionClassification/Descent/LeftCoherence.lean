import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Coherence along 1-morphisms from a coherent section

Comparisons of objects and families of 2-morphisms are coherent if 1-morphisms from a coherent
section commute with them and whiskering with the images of these is faithful.

* `TwoDiagram.PreSection.isCoherent_of_left`: comparisons of objects.
* `TwoDiagram.Section.exists_hom₂_of_left`: families of 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram

theorem mul_eq_mul_of_isUnit_right {M : Type*} [Monoid M]
    {a a' b c c' d h h₁ h₂ s s' t x y₁ y₂ y₃ y₄ y₅ : M}
    (e₁ : y₁ * s = a * (b * d)) (e₂ : y₂ * t = s * (c * h)) (e₃ : y₃ * s' = b * (c' * h₁))
    (e₄ : y₄ * t = a' * (s' * h₂)) (e₅ : c' * x = d * c) (e₆ : y₅ * a' = a * y₃)
    (e₇ : x * h = h₁ * h₂) (ht : IsUnit t) : y₁ * y₂ = y₅ * y₄ := by
  refine ht.mul_right_cancel ?_
  calc y₁ * y₂ * t = a * (b * d) * (c * h) := by rw [← e₁, mul_assoc, e₂, mul_assoc]
    _ = a * (b * (c' * (x * h))) := by
        rw [← mul_assoc c', e₅]; simp only [mul_assoc]
    _ = a * (y₃ * s') * h₂ := by rw [e₇, e₃]; simp only [mul_assoc]
    _ = y₅ * y₄ * t := by rw [mul_assoc y₅, e₄, ← mul_assoc y₅, e₆]; simp only [mul_assoc]

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

section

variable {x : D.Section} {z : PreSection D} (f : ∀ p, x.obj p ⟶ z.obj p)
  (κ : ∀ {p q : P} (u : p ⟶ q), D.act u (f p) ≫ z.map u ≅ x.map u ≫ f q)
  (hκ : ∀ {p q r : P} (u : p ⟶ q) (v : q ⟶ r),
    left (D.act v (D.act u (f p))) (cell (z.comp u v).hom) * cell (κ (u ≫ v)).hom =
      right (z.map v) (cell (D.act₂ v (κ u).hom)) *
        left (D.act v (x.map u)) (cell (κ v).hom) * right (f r) (cell (x.comp u v).hom))

include hκ

/-- Comparisons are coherent after whiskering with 1-morphisms from a coherent section that commute
with them. -/
theorem PreSection.left_coherence {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    left (D.act w (D.act v (D.act u (f p))))
        (right (z.map w) (cell (D.act₂ w (z.comp u v).hom)) * cell (z.comp (u ≫ v) w).hom) =
      left (D.act w (D.act v (D.act u (f p))))
        (left (D.act w (D.act v (z.map u))) (cell (z.comp v w).hom) *
          cell (z.comp u (v ≫ w)).hom) := by
  have e₁ := congrArg (fun t => right (z.map w) (mapFun (D.fn w) t)) (hκ u v)
  have e₂ := hκ (u ≫ v) w
  have e₃ := congrArg (left (D.act w (D.act v (x.map u)))) (hκ v w)
  have e₄ := hκ u (v ≫ w)
  have e₅ := exchange (D.act₂ w (x.comp u v).hom) (κ w).hom
  have e₆ := exchange (D.act₂ w (D.act₂ v (κ u).hom)) (z.comp v w).hom
  have e₇ := congrArg (right (f s)) (x.assoc u v w)
  simp only [map_mul, mapFun_fn_left, mapFun_fn_right, mapFun_fn_cell, act_comp, act_eqToHom,
    left_eqToHom_comp, right_eqToHom_comp, left_comp_apply, right_comp_apply, left_right_apply,
    left_act, mul_assoc, cell_act₂] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ ⊢
  have h₁ : left (D.act w (D.act (u ≫ v) (f p))) =
      left (D.act w (D.act v (D.act u (f p)))) :=
    left_arr (arr_act_congr _ w (arr_act_act _ u v _))
  have h₂ : cell (κ ((u ≫ v) ≫ w)).hom = cell (κ (u ≫ v ≫ w)).hom := by
    rw [Category.assoc]
  rw [h₁, h₂] at e₂
  exact mul_eq_mul_of_isUnit_right e₁ e₂ e₃ e₄ e₅ e₆ e₇ (isUnit_cell (κ (u ≫ v ≫ w)))

/-- Comparisons are coherent if 1-morphisms from a coherent section commute with them and whiskering
with their images is faithful. -/
theorem PreSection.isCoherent_of_left
    (hf : ∀ {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) {d : D.cat s}
      {g h : D.onObj w (D.onObj v (D.onObj u (z.obj p))) ⟶ d} {α β : g ⟶ h},
        D.act w (D.act v (D.act u (f p))) ◁ α = D.act w (D.act v (D.act u (f p))) ◁ β → α = β) :
    z.IsCoherent := fun p q r s u v w => by
  obtain ⟨α, hα⟩ := (z.isCell_left u v w).exists_hom
  obtain ⟨β, hβ⟩ := (z.isCell_right u v w).exists_hom
  refine hα.symm.trans ((congrArg cell (hf u v w (cell_injective ?_))).trans hβ)
  rw [← left_cell, ← left_cell, hα, hβ, left_coherence f κ hκ]

end

/-- Families of 2-morphisms are natural if they are so after whiskering with a 1-morphism and
whiskering with its images is faithful. -/
theorem Section.exists_hom₂_of_left {x y z : D.Section} (f : x ⟶ y) {g h : y ⟶ z}
    (hf : ∀ {p q : P} (u : p ⟶ q) {d : D.cat q} {i j : D.onObj u (y.obj p) ⟶ d} {α β : i ⟶ j},
      D.act u (f.app p) ◁ α = D.act u (f.app p) ◁ β → α = β)
    (η : ∀ p, g.app p ⟶ h.app p) (θ : f ≫ g ⟶ f ≫ h) (hθ : ∀ p, θ.app p = f.app p ◁ η p) :
    ∃ η' : g ⟶ h, ∀ p, η'.app p = η p := by
  refine ⟨⟨η, fun {p q} u => hf u (cell_injective ?_)⟩, fun p => rfl⟩
  have e : right (z.map u) (cell (D.act₂ u (f.app p ◁ η p))) *
      cell ((Section.Hom.comp₁ f h).naturality u).hom =
        cell ((Section.Hom.comp₁ f g).naturality u).hom *
          left (x.map u) (cell (f.app q ◁ η q)) := by
    have e := θ.cell_naturality u
    rw [hθ, hθ] at e
    exact e
  have e₁ := exchange (f.naturality u).hom (η q)
  rw [cell_act₂_whiskerLeft, Section.Hom.cell_comp₁, Section.Hom.cell_comp₁, ← left_cell, mul_assoc,
    ← left_comp_apply, ← e₁, left_comp_apply, ← left_right_apply, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul] at e
  have e₂ := ((isUnit_cell (f.naturality u)).map (right (h.app q))).mul_right_cancel e
  rw [← left_cell, ← left_cell, cell_comp, cell_comp, ← right_cell, ← left_cell, e₂]

end TwoDiagram

end FurtherProofs.CoherentSections
