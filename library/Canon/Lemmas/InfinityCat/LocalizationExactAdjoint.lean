import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ReplacementAdjunction

/-!
# Adjunctions of exact functors on localisations

An adjunction of categories both of whose functors respect classes of morphisms containing the
identities descends to the localisations of the nerves, and any extension of the left adjoint to
the localisations is again a left adjoint, so it preserves all colimits.

## Main results

* `InfinityCat.exists_adjunction_of_localization`: an extension of the left adjoint is a left
  adjoint.
* `InfinityCat.preservesColimitsOfShape_of_localization`: it preserves colimits.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory

noncomputable section

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {W : MorphismProperty A}
  {W' : MorphismProperty B} [W.ContainsIdentities] [W'.ContainsIdentities] {l : A ⥤ B} {r : B ⥤ A}
  {LA LB : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ LA} {j : nerveQCat B ⟶ LB}

open CobordismGeneral.Localisation in
/-- An extension to the localisations of a left adjoint that respects the classes, as does its
right adjoint, has a right adjoint. -/
theorem exists_adjunction_of_localization (hi : IsLocalizationAt (nerveEdges W) i.hom)
    (hj : IsLocalizationAt (nerveEdges W') j.hom) (adj : l ⊣ r)
    (hl : ∀ ⦃x y : A⦄ (f : x ⟶ y), W f → W' (l.map f))
    (hr : ∀ ⦃x y : B⦄ (f : x ⟶ y), W' f → W (r.map f)) {Φ : LA ⟶ LB}
    (hΦ : AreNaturallyEquivalent (i.hom ≫ Φ.hom) (nerveMap l ≫ j.hom)) :
    ∃ R : LB ⟶ LA, Nonempty (InfinityCat.Adjunction Φ R) := by
  have := LA.property
  have := LB.property
  obtain ⟨L, R, hL, -, ⟨a⟩⟩ := exists_adjunction_of_replacements hi hj adj (R := 𝟭 A) (M := 𝟭 A)
    (𝟙 _) (𝟙 _) (C := 𝟭 B) (𝟙 _) (fun x => W.id_mem x) (fun x => W.id_mem x)
    (fun x => W'.id_mem x) hl hr (fun x => hl _ (W.id_mem x)) (fun x => hl _ (W.id_mem x))
    (fun x => hr _ (W'.id_mem x))
  have hLΦ : AreNaturallyEquivalent L.hom Φ.hom :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hi LB.property
      (natEquiv_trans (natEquiv_of_areNaturallyEquivalent hL)
        (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hΦ))))
  obtain ⟨e⟩ := nonempty_iso_of_areNaturallyEquivalent hLΦ
  obtain ⟨a'⟩ := (Adjunction.nonempty_iff_bicategory L R).1 ⟨a⟩
  exact ⟨R, (Adjunction.nonempty_iff_bicategory Φ R).2 (a'.nonempty_of_isoLeft e)⟩

/-- An extension to the localisations of a left adjoint that respects the classes, as does its
right adjoint, preserves colimits. -/
theorem preservesColimitsOfShape_of_localization (hi : IsLocalizationAt (nerveEdges W) i.hom)
    (hj : IsLocalizationAt (nerveEdges W') j.hom) (adj : l ⊣ r)
    (hl : ∀ ⦃x y : A⦄ (f : x ⟶ y), W f → W' (l.map f))
    (hr : ∀ ⦃x y : B⦄ (f : x ⟶ y), W' f → W (r.map f)) {Φ : LA ⟶ LB}
    (hΦ : AreNaturallyEquivalent (i.hom ≫ Φ.hom) (nerveMap l ≫ j.hom)) (K : SSet.{max u v}) :
    PreservesColimitsOfShape K Φ.hom := fun _ _ hh =>
  let ⟨_, ⟨a⟩⟩ := exists_adjunction_of_localization hi hj adj hl hr hΦ
  a.isColimitCocone_comp hh

end InfinityCat

end
