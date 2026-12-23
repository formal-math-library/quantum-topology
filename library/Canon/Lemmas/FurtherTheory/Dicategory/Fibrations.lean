/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.Dicategory.Data
import Mathlib.CategoryTheory.Groupoid

/-!
# The fibrations in the 0-data of a dicategory

Source and target of the 1-cells of a dicategory are a fibration over the pairs of 0-cells, and
source and target of the 2-cells are one over the pairs of parallel 1-cells.  The definition writes
both conditions out on objects and isomorphisms; here they are read on the two functors.

## Main results

* `FurtherTheory.Dicategory.exists_cells_iff`: three objects with sources and targets are 0-data
  exactly when the first two are groupoids and the two functors are isofibrations.
-/

universe u v

namespace FurtherTheory.Dicategory

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

section Functors

variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- The functor to the pairs is an isofibration exactly when pairs of isomorphisms lift. -/
theorem isIsofibration_prod'_iff (s t : A ⥤ B) :
    IsIsofibration (s.prod' t) ↔ ∀ (x : A) {a b : B} (φ : s.obj x ≅ a) (ψ : t.obj x ≅ b),
      ∃ (x' : A) (e : x ≅ x') (ha : s.obj x' = a) (hb : t.obj x' = b),
        s.map e.hom ≫ eqToHom ha = φ.hom ∧ t.map e.hom ≫ eqToHom hb = ψ.hom := by
  refine ⟨fun h x a b φ ψ => ?_, fun h => ⟨fun x ⟨a, b⟩ e => ?_⟩⟩
  · obtain ⟨x', e, h', w⟩ := h.exists_lift x (y := (a, b)) (φ.prod ψ)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨x', e, rfl, rfl, congrArg Prod.fst w, congrArg Prod.snd w⟩
  · obtain ⟨x', e', ha, hb, h₁, h₂⟩ := h x (a := a) (b := b)
      ((CategoryTheory.Prod.fst B B).mapIso e) ((CategoryTheory.Prod.snd B B).mapIso e)
    subst ha hb
    exact ⟨x', e', rfl, Prod.ext h₁ h₂⟩

/-- Two arrows have one image in the pairs exactly when both their images are equal. -/
theorem map_prod'_eq_iff (s t : B ⥤ C) {x y x' y' : B} (f : x ⟶ y) (g : x' ⟶ y')
    (hx : (s.prod' t).obj x = (s.prod' t).obj x') (hy : (s.prod' t).obj y = (s.prod' t).obj y') :
    (s.prod' t).map f ≫ eqToHom hy = eqToHom hx ≫ (s.prod' t).map g ↔
      IsEqUpTo (s.map f) (s.map g) ∧ IsEqUpTo (t.map f) (t.map g) := by
  obtain ⟨hx₁, hx₂⟩ := Prod.mk.inj hx
  obtain ⟨hy₁, hy₂⟩ := Prod.mk.inj hy
  simp [Prod.ext_iff, IsEqUpTo, hx₁, hx₂, hy₁, hy₂, comp_eqToHom_iff]

/-- The functor to the pairs of parallel objects is an isofibration exactly when the pairs of
isomorphisms that agree on the ends lift. -/
theorem isIsofibration_lift_iff (s t : B ⥤ C) (s' t' : A ⥤ B)
    (h : s' ⋙ s.prod' t = t' ⋙ s.prod' t) :
    IsIsofibration (StrictPullback.lift s' t' h) ↔
      ∀ (x : A) {D E : B} (φ : s'.obj x ≅ D) (ψ : t'.obj x ≅ E),
        IsEqUpTo (s.map φ.hom) (s.map ψ.hom) → IsEqUpTo (t.map φ.hom) (t.map ψ.hom) →
        ∃ (x' : A) (e : x ≅ x') (hs : s'.obj x' = D) (ht : t'.obj x' = E),
          s'.map e.hom ≫ eqToHom hs = φ.hom ∧ t'.map e.hom ≫ eqToHom ht = ψ.hom := by
  refine ⟨fun H x D E φ ψ hs ht => ?_, fun H => ⟨fun x ⟨D, E, hDE⟩ e => ?_⟩⟩
  · obtain ⟨x', e, h', w⟩ := H.exists_lift x
      (y := ⟨D, E, Prod.ext hs.choose_spec.choose.symm ht.choose_spec.choose.symm⟩)
      (StrictPullback.isoMk φ ψ ((map_prod'_eq_iff s t _ _ _ _).2 ⟨hs, ht⟩))
    obtain ⟨rfl, rfl⟩ := StrictPullback.mk.inj h'
    exact ⟨x', e, rfl, rfl, congrArg StrictPullback.Hom.fst w, congrArg StrictPullback.Hom.snd w⟩
  · obtain ⟨hs', ht'⟩ := (map_prod'_eq_iff s t _ _ _ _).1 e.hom.w
    obtain ⟨x', e', hs, ht, h₁, h₂⟩ := H x (D := D) (E := E)
      ((StrictPullback.π₁ _ _).mapIso e) ((StrictPullback.π₂ _ _).mapIso e) hs' ht'
    subst hs ht
    exact ⟨x', e', rfl, StrictPullback.hom_ext h₁ h₂⟩

end Functors

/-- **The 0-data of a dicategory.**  Three objects with sources and targets are 0-data exactly when
the first two are groupoids, source and target of a 2-cell are parallel, and the functors from the
1-cells to the pairs of 0-cells and from the 2-cells to the pairs of parallel 1-cells are
isofibrations. -/
theorem exists_cells_iff {K : ConcreteTwoCategory.{u, v}} {C₀ C₁ C₂ : K.Obj} (s₀ t₀ : C₁ ⟶ C₀)
    (s₁ t₁ : C₂ ⟶ C₁) :
    (∃ C : FieldTheoryResults.Dicategory.Cells K, (⟨C.C₀, C.C₁, C.C₂, C.s₀, C.t₀, C.s₁, C.t₁⟩ :
      Σ C₀ C₁ C₂ : K.Obj, (C₁ ⟶ C₀) × (C₁ ⟶ C₀) × (C₂ ⟶ C₁) × (C₂ ⟶ C₁)) =
        ⟨C₀, C₁, C₂, s₀, t₀, s₁, t₁⟩) ↔
      IsGroupoid C₀.carrier ∧ IsGroupoid C₁.carrier ∧
        t₁ ≫ s₀ = s₁ ≫ s₀ ∧ t₁ ≫ t₀ = s₁ ≫ t₀ ∧
        IsIsofibration (s₀.toFunctor.prod' t₀.toFunctor) ∧
        ∃ h : s₁.toFunctor ⋙ s₀.toFunctor.prod' t₀.toFunctor =
            t₁.toFunctor ⋙ s₀.toFunctor.prod' t₀.toFunctor,
          IsIsofibration (StrictPullback.lift s₁.toFunctor t₁.toFunctor h) := by
  constructor
  · rintro ⟨C, hC⟩
    cases hC
    exact ⟨⟨C.isIso₀⟩, ⟨C.isIso₁⟩, C.target_source, C.target_target,
      (isIsofibration_prod'_iff _ _).2 C.fibration₁,
      congrArg₂ Functor.prod' (congrArg Hom.toFunctor C.target_source.symm)
        (congrArg Hom.toFunctor C.target_target.symm),
      (isIsofibration_lift_iff _ _ _ _ _).2 C.fibration₂⟩
  · rintro ⟨h₀, h₁, hs, ht, hf, h, hg⟩
    exact ⟨⟨C₀, C₁, C₂, s₀, t₀, s₁, t₁, hs, ht, h₀.all_isIso, h₁.all_isIso,
      (isIsofibration_prod'_iff _ _).1 hf, (isIsofibration_lift_iff _ _ _ _ h).1 hg⟩, rfl⟩

end FurtherTheory.Dicategory
