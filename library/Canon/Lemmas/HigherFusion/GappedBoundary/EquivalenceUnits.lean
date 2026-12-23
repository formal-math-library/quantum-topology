/-
The units of an adjunction whose left adjoint is an equivalence.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Adjunctions with an equivalence as left adjoint

In a bicategory the unit and the counit of an adjunction whose left adjoint is isomorphic to an
equivalence are invertible.

* `CategoryTheory.Bicategory.Adjunction.isIso_unit_and_counit`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The unit and the counit of an adjunction with an equivalence as left adjoint are
invertible. -/
theorem Adjunction.isIso_unit_and_counit (adj : f ⊣ g) (e : Equivalence a b) (i : e.hom ≅ f) :
    IsIso adj.unit ∧ IsIso adj.counit := by
  let adj₀ : e.hom ⊣ e.inv :=
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  let adj₁ := adj.ofIsoLeft i.symm
  let θ := conjugateIsoEquiv adj₀ adj₁ (Iso.refl e.hom)
  have hu : IsIso adj₁.unit := by
    have h := unit_conjugateEquiv adj₀ adj₁ (𝟙 e.hom)
    rw [id_whiskerRight, Category.comp_id] at h
    rw [← h]
    exact inferInstanceAs (IsIso (e.unit.hom ≫ e.hom ◁ θ.hom))
  have hc : IsIso adj₁.counit := by
    have h := conjugateEquiv_counit adj₀ adj₁ (𝟙 e.hom)
    rw [whiskerLeft_id, Category.id_comp] at h
    refine @IsIso.of_isIso_comp_left _ _ _ _ _ (θ.hom ▷ e.hom) _ _ ?_
    exact (show θ.hom ▷ e.hom ≫ adj₁.counit = e.counit.hom from h) ▸ e.counit.isIso_hom
  exact ⟨@IsIso.of_isIso_comp_right _ _ _ _ _ adj.unit (i.symm.hom ▷ g) _ hu,
    @IsIso.of_isIso_comp_left _ _ _ _ _ (g ◁ i.symm.inv) adj.counit _ hc⟩

end CategoryTheory.Bicategory
