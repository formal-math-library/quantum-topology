import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Functors that are equivalences on localisations

Let `l : A ⥤ B` and `r : B ⥤ A` be functors between categories with classes of morphisms, `r`
respecting them, with a zigzag `l ⋙ r ⟵ R ⟶ 𝟭` and a map `r ⋙ l ⟶ 𝟭` in the classes.  A functor
of the localisations that `l` induces is then an equivalence.

## Main results

* `InfinityCat.isEquivalence_of_comp_nerveMap_of_zigzag`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

open CobordismGeneral.Localisation in
/-- **A functor invertible up to zigzags in the classes is an equivalence on localisations.** -/
theorem isEquivalence_of_comp_nerveMap_of_zigzag {L M : SSet.{max u v}} [Quasicategory L]
    [Quasicategory M] {S : MorphismProperty A} {T : MorphismProperty B} {i : nerve A ⟶ L}
    {j : nerve B ⟶ M} (hi : IsLocalizationAt (nerveEdges S) i)
    (hj : IsLocalizationAt (nerveEdges T) j) (l : A ⥤ B) (r : B ⥤ A)
    (hr : ∀ ⦃x y : B⦄ (f : x ⟶ y), T f → S (r.map f)) {R : A ⥤ A} (σ : R ⟶ 𝟭 A)
    (τ : R ⟶ l ⋙ r) (hσ : ∀ a, S (σ.app a)) (hτ : ∀ a, S (τ.app a)) (c : r ⋙ l ⟶ 𝟭 B)
    (hc : ∀ b, T (c.app b)) {F : L ⟶ M}
    (hF : AreNaturallyEquivalent (i ≫ F) (nerveMap l ≫ j)) : IsEquivalence F := by
  obtain ⟨g, hg⟩ := exists_extension hj ‹Quasicategory L› (nerveMap r ≫ i)
    fun e he => hi.1 _ (hr _ he)
  have hF' := natEquiv_of_areNaturallyEquivalent hF
  have h₁ := natEquiv_nerveMap_comp_of_app hi.1 σ hσ
  have h₂ := natEquiv_nerveMap_comp_of_app hi.1 τ hτ
  have h₃ := natEquiv_nerveMap_comp_of_app hj.1 c hc
  have e₁ : nerveMap (l ⋙ r) = nerveMap l ≫ nerveMap r := rfl
  have e₂ : nerveMap (r ⋙ l) = nerveMap r ≫ nerveMap l := rfl
  have eA : nerveMap (𝟭 A) = 𝟙 (nerve A) := rfl
  have eB : nerveMap (𝟭 B) = 𝟙 (nerve B) := rfl
  rw [eA, Category.id_comp] at h₁
  rw [e₁, Category.assoc] at h₂
  rw [e₂, Category.assoc, eB, Category.id_comp] at h₃
  have hLL : NatEquiv (F ≫ g) (𝟙 L) := by
    refine natEquiv_of_comp hi ‹Quasicategory L› ?_
    rw [← Category.assoc, Category.comp_id]
    refine natEquiv_trans (natEquiv_comp_right hF' g) ?_
    rw [Category.assoc]
    exact natEquiv_trans (natEquiv_comp_left _ hg) (natEquiv_trans (natEquiv_symm h₂) h₁)
  have hMM : NatEquiv (g ≫ F) (𝟙 M) := by
    refine natEquiv_of_comp hj ‹Quasicategory M› ?_
    rw [← Category.assoc, Category.comp_id]
    refine natEquiv_trans (natEquiv_comp_right hg F) ?_
    rw [Category.assoc]
    exact natEquiv_trans (natEquiv_comp_left _ hF') h₃
  exact ⟨inferInstance, inferInstance, g, areNaturallyEquivalent_of_natEquiv (natEquiv_symm hLL),
    areNaturallyEquivalent_of_natEquiv hMM⟩

end InfinityCat
