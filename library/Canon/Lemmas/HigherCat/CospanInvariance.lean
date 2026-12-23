import Canon.Lemmas.HigherCat.BaseChange

/-!
# Invariance of homotopy fibre products of Kan complexes

A map of cospans of Kan complexes whose three components are weak homotopy equivalences induces
a weak homotopy equivalence of homotopy fibre products; so the comparison map of a commuting
square into the homotopy fibre product of one cospan is a weak homotopy equivalence exactly when
the comparison map of the transported square into that of the other is.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- Homotopy fibre products are invariant under weak homotopy equivalences of cospans of Kan
complexes: a map of cospans whose three components are weak homotopy equivalences induces a
weak homotopy equivalence of homotopy fibre products. -/
theorem isWeakEquivalence_hoPullback_map_of_isWeakEquivalence {X Y Z X' Y' Z' : SSet.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    {γ : Z ⟶ Z'} (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)
    (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X']
    [SSet.KanComplex Y'] [SSet.KanComplex Z'] :
    IsWeakEquivalence (hoPullback.map α β γ hf hg) := by
  have h₁ := isWeakEquivalence_hoPullback_map_base hγ (f := f) (g := g) (f' := f ≫ γ)
    (g' := g ≫ γ) (Category.id_comp _).symm (Category.id_comp _).symm
  have h₂ := isWeakEquivalence_hoPullback_map hα hβ (f' := f ≫ γ) (g' := g ≫ γ) (f := f')
    (g := g') (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, hg])
  have e : hoPullback.map α β γ hf hg =
      hoPullback.map (f := f) (g := g) (f' := f ≫ γ) (g' := g ≫ γ) (𝟙 X) (𝟙 Y) γ
          (Category.id_comp _).symm (Category.id_comp _).symm ≫
        hoPullback.map (f := f ≫ γ) (g := g ≫ γ) (f' := f') (g' := g') α β (𝟙 Z')
          (by rw [Category.comp_id, hf]) (by rw [Category.comp_id, hg]) :=
    hoPullback.hom_ext (by simp) (by simp) (by simp)
  rw [e]
  exact h₁.comp h₂

/-- Let a map of cospans of Kan complexes have weak homotopy equivalences as its three
components, and let a commuting square be given on the first cospan. Its comparison map into
the homotopy fibre product of the first cospan is a weak homotopy equivalence exactly when the
comparison map of the transported square into the homotopy fibre product of the second cospan
is one. -/
theorem isWeakEquivalence_hoPullback_lift_comp_iff {W X Y Z X' Y' Z' : SSet.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    {γ : Z ⟶ Z'} (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)
    (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
    [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex X']
    [SSet.KanComplex Y'] [SSet.KanComplex Z'] {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g)
    (w' : (a ≫ α) ≫ f' = (b ≫ β) ≫ g') :
    IsWeakEquivalence (hoPullback.lift w') ↔ IsWeakEquivalence (hoPullback.lift w) := by
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα hβ hγ hf hg
  have e : hoPullback.lift w ≫ hoPullback.map α β γ hf hg = hoPullback.lift w' :=
    hoPullback.lift_map w α β γ hf hg
  rw [← e]
  exact ⟨fun h => IsWeakEquivalence.of_comp_right hm h, fun h => h.comp hm⟩

end HigherCat
