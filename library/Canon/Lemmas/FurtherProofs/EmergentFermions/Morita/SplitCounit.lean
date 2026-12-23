/-
1-morphisms with a right adjoint whose counit has a section.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions whose counit has a section

A 1-morphism `f` with a right adjoint `g` presents its target as a summand of its source when the
counit `g ≫ f ⟶ 𝟙` has a section.

## Main results

* `FurtherProofs.EmergentFermions.HasSplitCounit`: such 1-morphisms; equivalences, composites and
  images under pseudofunctors are among them
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D] {a b c : B}

/-- A right adjoint whose counit has a section. -/
def HasSplitCounit (f : a ⟶ b) : Prop :=
  ∃ (g : b ⟶ a) (adj : Bicategory.Adjunction f g) (s : 𝟙 b ⟶ g ≫ f), s ≫ adj.counit = 𝟙 (𝟙 b)

/-- An equivalence has one. -/
theorem hasSplitCounit_of_isEquivalence {f : a ⟶ b} (h : Bicategory.IsEquivalence f) :
    HasSplitCounit f := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  exact ⟨g, ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩, E.counit.inv,
    E.counit.inv_hom_id⟩

/-- Composites have one. -/
theorem HasSplitCounit.comp {f : a ⟶ b} {g : b ⟶ c} (hf : HasSplitCounit f)
    (hg : HasSplitCounit g) : HasSplitCounit (f ≫ g) := by
  obtain ⟨f', adj, s, hs⟩ := hf
  obtain ⟨g', adj', s', hs'⟩ := hg
  refine ⟨g' ≫ f', adj.comp adj', s' ⊗≫ g' ◁ s ▷ g ⊗≫ 𝟙 _, ?_⟩
  calc (s' ⊗≫ g' ◁ s ▷ g ⊗≫ 𝟙 _) ≫ Adjunction.compCounit adj adj'
      = s' ⊗≫ g' ◁ (s ≫ adj.counit) ▷ g ⊗≫ adj'.counit := by
        simp only [Adjunction.compCounit]
        bicategory
    _ = s' ≫ adj'.counit := by rw [hs]; bicategory
    _ = _ := hs'

/-- Images have one. -/
theorem HasSplitCounit.map {f : a ⟶ b} (hf : HasSplitCounit f) (F : B ⥤ᵖ D) :
    HasSplitCounit (F.map f) := by
  obtain ⟨g, adj, s, hs⟩ := hf
  refine ⟨F.map g, F.mapAdjunction adj, (F.mapId b).inv ≫ F.map₂ s ≫ (F.mapComp g f).hom, ?_⟩
  change ((F.mapId b).inv ≫ F.map₂ s ≫ (F.mapComp g f).hom) ≫ (F.mapComp g f).inv ≫
    F.map₂ adj.counit ≫ (F.mapId b).hom = 𝟙 (𝟙 (F.obj b))
  simp [← F.map₂_comp_assoc, hs]

end FurtherProofs.EmergentFermions
