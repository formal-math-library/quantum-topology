import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Int

/-!
# The square of an invertible object braids trivially with itself

In a symmetric monoidal category the endomorphisms of an invertible object commute, so for an
invertible `S` the braiding of `S ⊗ S` with itself is the identity: the twofold suspension of the
unit is even.

## Main results

* `LanglandsSpectral.comp_comm_of_invertible`: endomorphisms of invertible objects commute.
* `LanglandsSpectral.braiding_tensorSquare_self`: the square of an invertible object is even.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace LanglandsSpectral

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphisms of the unit commute. -/
theorem comp_comm_unit (u v : 𝟙_ C ⟶ 𝟙_ C) : u ≫ v = v ≫ u := by
  have hu : u = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ u ≫ (λ_ (𝟙_ C)).hom := by simp
  have hv : v = (λ_ (𝟙_ C)).inv ≫ v ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    simp [unitors_equal, unitors_inv_equal]
  rw [hu, hv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc]

/-- The endomorphisms of an invertible object commute. -/
theorem comp_comm_of_invertible (X : C) [(tensorRight X).IsEquivalence] (f g : X ⟶ X) :
    f ≫ g = g ≫ f := by
  obtain ⟨u, hu⟩ := (tensorRight X).map_surjective ((λ_ X).hom ≫ f ≫ (λ_ X).inv)
  obtain ⟨v, hv⟩ := (tensorRight X).map_surjective ((λ_ X).hom ≫ g ≫ (λ_ X).inv)
  have hf : f = (λ_ X).inv ≫ (tensorRight X).map u ≫ (λ_ X).hom := by rw [hu]; simp
  have hg : g = (λ_ X).inv ≫ (tensorRight X).map v ≫ (λ_ X).hom := by rw [hv]; simp
  rw [hf, hg]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, comp_comm_unit u v]

/-- **The square of an invertible object is even.** -/
theorem braiding_tensorSquare_self [SymmetricCategory C] (S : C)
    [(tensorRight S).IsEquivalence] [(tensorRight (S ⊗ S)).IsEquivalence] :
    (β_ (S ⊗ S) (S ⊗ S)).hom = 𝟙 _ := by
  obtain ⟨g, hg⟩ := (tensorRight S).map_surjective (β_ S S).hom
  change g ▷ S = (β_ S S).hom at hg
  have hswap : S ◁ g = g ▷ S := by
    have h : (g ▷ S) ≫ (β_ S S).hom = (β_ S S).hom ≫ S ◁ g :=
      BraidedCategory.braiding_naturality_left g S
    rw [comp_comm_of_invertible (S ⊗ S) (g ▷ S) _] at h
    exact ((cancel_epi (β_ S S).hom).1 h).symm
  have hsq : (β_ S S).hom ≫ (β_ S S).hom = 𝟙 _ := SymmetricCategory.symmetry S S
  have hTS : (β_ (S ⊗ S) S).hom = (α_ S S S).hom := by
    rw [BraidedCategory.braiding_tensor_left_hom]
    conv_lhs => rw [← hg]
    have h₁ : S ◁ (g ▷ S) = (α_ S S S).inv ≫ (S ◁ g) ▷ S ≫ (α_ S S S).hom := by
      simp [MonoidalCategory.whisker_assoc]
    rw [h₁, hswap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hg, hsq, id_whiskerRight, Category.id_comp]
  rw [BraidedCategory.braiding_tensor_right_hom, hTS]
  simp

end LanglandsSpectral
