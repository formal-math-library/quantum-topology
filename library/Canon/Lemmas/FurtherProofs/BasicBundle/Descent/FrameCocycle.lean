/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Line

/-!
# Frame cocycles on a stack

A frame cocycle on a stack, for an object `a`, gives a unit for any two maps from an object to `a`.
For an object `b` with maps to `y` and to `a` it gives a unit cocycle for the map of bases.

## Main definitions

* `AlgebraicGeometry.FrameCocycle p a`: the frame cocycles.
* `AlgebraicGeometry.FrameCocycle.unitCocycle c s t`: the unit cocycle of a map of bases.
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open Functor.IsFiberedInGroupoids

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] (p : Y ⥤ Over B)

/-- A **frame cocycle** on a stack, for an object `a`: for any two maps from an object to `a` a unit
on its base, natural and multiplicative. -/
structure FrameCocycle (a : Y) where
  /-- The unit of two maps. -/
  unit {z : Y} (f g : z ⟶ a) : Γ((p.obj z).left, ⊤)ˣ
  /-- The units are natural. -/
  map_unit {z' z : Y} (h : z' ⟶ z) (f g : z ⟶ a) :
    (p.map h).left.appTop (unit f g).val = unit (h ≫ f) (h ≫ g)
  /-- The units are multiplicative. -/
  mul_unit {z : Y} (f g k : z ⟶ a) : unit f g * unit g k = unit f k

namespace FrameCocycle

variable {p} {a b y : Y} (c : FrameCocycle p a) [p.IsFiberedInGroupoids] (s : b ⟶ y) (t : b ⟶ a)

/-- Two points of the base of `b` over one point of the base of `y` have one unit. -/
theorem existsUnique_unit {T : Scheme.{u}} (x x' : T ⟶ (p.obj b).left)
    (h : x ≫ (p.map s).left = x' ≫ (p.map s).left) :
    ∃! r : Γ(T, ⊤)ˣ, ∀ (z : Y) (U V : z ⟶ b) (_ : U ≫ s = V ≫ s) (e : (p.obj z).left ⟶ T),
      (p.map U).left = e ≫ x → (p.map V).left = e ≫ x' →
        e.appTop r.val = c.unit (U ≫ t) (V ≫ t) := by
  let R : Over B := Over.mk (x ≫ (p.obj b).hom)
  let f : R ⟶ p.obj b := Over.homMk x
  have hx' : x' ≫ (p.obj b).hom = x ≫ (p.obj b).hom := by
    rw [← Over.w (p.map s), ← Category.assoc, ← h, Category.assoc]
  let f' : R ⟶ p.obj b := Over.homMk x' hx'
  have hf : f ≫ p.map s = f' ≫ p.map s := Over.OverMorphism.ext h
  let z₀ := restrict p b f
  let U₀ : z₀ ⟶ b := restrictMap p b f
  let ε : p.obj z₀ ⟶ R := eqToHom (restrict_obj p b f)
  obtain ⟨V₀, ⟨hV₀, hUV₀⟩, -⟩ := existsUnique_lift (p := p) s (U₀ ≫ s) (ε ≫ f') (by
    rw [Category.assoc, ← hf, p.map_comp, map_restrictMap, Category.assoc])
  have hU₀ : p.map U₀ = ε ≫ f := map_restrictMap p b f
  let r : Γ(T, ⊤)ˣ := Units.map (inv ε).left.appTop.hom.toMonoidHom (c.unit (U₀ ≫ t) (V₀ ≫ t))
  refine ⟨r, fun z U V hUV e he he' => ?_, fun r' hr' => Units.ext ?_⟩
  · let e' : p.obj z ⟶ R := Over.homMk e (by
      change e ≫ x ≫ _ = _
      rw [← Category.assoc, ← he, Over.w])
    obtain ⟨χ, ⟨hχ, hχU⟩, -⟩ := existsUnique_lift (p := p) U₀ U (e' ≫ inv ε) (by
      rw [hU₀, Category.assoc, IsIso.inv_hom_id_assoc]
      exact Over.OverMorphism.ext he.symm)
    have hχV : χ ≫ V₀ = V := hom_ext (p := p) s (by
      rw [p.map_comp, hχ, hV₀, Category.assoc, IsIso.inv_hom_id_assoc]
      exact Over.OverMorphism.ext he'.symm) (by
      rw [Category.assoc, hUV₀, ← Category.assoc, hχU, hUV])
    have h1 := c.map_unit χ (U₀ ≫ t) (V₀ ≫ t)
    rw [hχ, ← Category.assoc, ← Category.assoc, hχU, hχV] at h1
    refine Eq.trans ?_ h1
    rw [Over.comp_left, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    rfl
  · have h1 := hr' z₀ U₀ V₀ hUV₀.symm ε.left (congrArg CommaMorphism.left hU₀)
      (congrArg CommaMorphism.left hV₀)
    change r'.val = (inv ε).left.appTop (c.unit (U₀ ≫ t) (V₀ ≫ t)).val
    rw [← h1, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
      IsIso.inv_hom_id, Over.id_left, Scheme.Hom.id_appTop]
    rfl

/-- The unit cocycle of the map of bases. -/
def unitCocycle : Scheme.UnitCocycle (p.map s).left where
  unit x x' h := (c.existsUnique_unit s t x x' h).choose
  map_unit {T' T} g x x' h := by
    have h' : (g ≫ x) ≫ (p.map s).left = (g ≫ x') ≫ (p.map s).left := by
      rw [Category.assoc, h, Category.assoc]
    refine congrArg Units.val ((c.existsUnique_unit s t _ _ h').unique
      (y₁ := Units.map g.appTop.hom.toMonoidHom (c.existsUnique_unit s t x x' h).choose)
      (fun z U V hUV e he he' => ?_) (c.existsUnique_unit s t _ _ h').choose_spec.1)
    refine Eq.trans ?_ ((c.existsUnique_unit s t x x' h).choose_spec.1 z U V hUV (e ≫ g)
      (he.trans (Category.assoc _ _ _).symm) (he'.trans (Category.assoc _ _ _).symm))
    rw [Scheme.Hom.comp_appTop]
    rfl
  mul_unit {T} x x' x'' h h' := by
    refine (c.existsUnique_unit s t _ _ (h.trans h')).unique (fun z U V hUV e he he' => ?_)
      (c.existsUnique_unit s t _ _ (h.trans h')).choose_spec.1
    obtain ⟨W, ⟨hW, hWU⟩, -⟩ := existsUnique_lift (p := p) s (U ≫ s)
      (Over.homMk (e ≫ x') (by
        rw [← Over.w (p.map U), he, ← Over.w (p.map s), Category.assoc, Category.assoc,
          reassoc_of% h])) (by
        rw [p.map_comp]
        exact Over.OverMorphism.ext (by
          change (e ≫ x') ≫ (p.map s).left = (p.map U).left ≫ (p.map s).left
          rw [he, Category.assoc, ← h, Category.assoc]))
    have hW' : (p.map W).left = e ≫ x' := congrArg CommaMorphism.left hW
    rw [Units.val_mul, map_mul, (c.existsUnique_unit s t x x' h).choose_spec.1 z U W hWU.symm e he
      hW', (c.existsUnique_unit s t x' x'' h').choose_spec.1 z W V (hWU.trans hUV) e hW' he',
      ← Units.val_mul, c.mul_unit]

/-- The unit of two maps is the unit of the maps of bases. -/
theorem unitCocycle_unit {z : Y} (U V : z ⟶ b) (h : U ≫ s = V ≫ s) :
    (c.unitCocycle s t).unit (p.map U).left (p.map V).left (by
      rw [← Over.comp_left, ← p.map_comp, h, p.map_comp, Over.comp_left]) =
        c.unit (U ≫ t) (V ≫ t) := by
  have h1 := (c.existsUnique_unit s t (p.map U).left (p.map V).left (by
      rw [← Over.comp_left, ← p.map_comp, h, p.map_comp, Over.comp_left])).choose_spec.1 z U V h
        (𝟙 _) (Category.id_comp _).symm (Category.id_comp _).symm
  rw [Scheme.Hom.id_appTop] at h1
  exact Units.ext h1

end FrameCocycle

end AlgebraicGeometry
