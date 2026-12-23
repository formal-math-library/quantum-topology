/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.DerivedTest

/-!
# Natural maps of a degree from an adjunction

Let `F ⊣ R` be adjoint functors of categories with shifts. If the values of a functor `L` are those
of `R` at the shifts by `d` of a functor `J`, the counit gives maps `F L ⟶ J⟦d⟧` that represent the
shifted maps into `L`.

## Main results

* `LanglandsSatake.exists_natural_maps_of_adjunction`
-/

noncomputable section

universe t s v v' u u'

open CategoryTheory Limits Category

namespace LanglandsSatake

section Adjunction

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E] [HasShift D ℤ]
  [HasShift E ℤ] {F : D ⥤ E} [F.CommShift ℤ] {R : E ⥤ D} (adj : F ⊣ R) {S : Type t}
  [Category.{s} S] (L : S ⥤ D) (J : S ⥤ E) {d : ℤ} (κ : L ≅ J ⋙ shiftFunctor E d ⋙ R)

include adj κ in
/-- If a functor `L` is the value of a right adjoint at the shifts of a functor `J`, there are
natural maps `F L ⟶ J⟦d⟧`, composition with which turns shifted maps into `L` into all shifted maps
from images into `J`. -/
theorem exists_natural_maps_of_adjunction :
    ∃ δ : ∀ M, ShiftedHom (F.obj (L.obj M)) (J.obj M) d,
      (∀ {M N : S} (f : M ⟶ N), F.map (L.map f) ≫ δ N = δ M ≫ (J.map f)⟦d⟧' ) ∧
      ∀ (W : D) (M : S) {i m : ℤ} (h : d + i = m), Function.Bijective
        fun v : ShiftedHom W (L.obj M) i => (v.map F).comp (δ M) h := by
  refine ⟨fun M => F.map (κ.hom.app M) ≫ adj.counit.app ((J.obj M)⟦d⟧), fun {M N} f => ?_,
    fun W M i m h => ?_⟩
  · have h := adj.counit.naturality (((J.map f)⟦d⟧' : (J.obj M)⟦d⟧ ⟶ (J.obj N)⟦d⟧))
    have h' := κ.hom.naturality f
    rw [assoc, ← F.map_comp_assoc, h', F.map_comp_assoc]
    exact congrArg _ h
  · have h₁ : Function.Bijective fun v : W ⟶ (L.obj M)⟦i⟧ => v ≫ (κ.hom.app M)⟦i⟧' :=
      (((shiftFunctor D i).mapIso (κ.app M)).homToEquiv (Z := W)).bijective
    have h₂ := ((((shiftFunctorAdd' E d i m h).app (J.obj M)).symm).homToEquiv
      (Z := F.obj W)).bijective
    convert h₂.comp ((SatakeTheory.bijective_map_comp_counit adj W ((J.obj M)⟦d⟧) i).comp h₁) using 1
    funext v
    simp only [Function.comp_apply, ShiftedHom.comp_mk₀]
    simp [ShiftedHom.comp, ShiftedHom.map]

end Adjunction

end LanglandsSatake

end
