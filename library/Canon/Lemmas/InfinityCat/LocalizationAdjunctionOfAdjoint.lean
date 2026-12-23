import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LocalizationAdjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Localisations of adjoint functors that preserve the inverted arrows

If `l ⊣ r` and both functors send the inverted arrows to inverted ones, the induced functors of
the localisations are adjoint.  An invertible counit stays invertible, as on sheaves the direct
image from an affine open.

## Main results

* `InfinityCat.exists_adjunction_of_adjoint`: the adjunction.
* `InfinityCat.exists_adjunction_fullyFaithful_of_adjoint`: with inverted counit, the right
  adjoint is fully faithful on homotopy categories.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {S : MorphismProperty A}
  {T : MorphismProperty B} {LA LB : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ LA}
  {j : nerveQCat B ⟶ LB}

/-- Adjoint functors that send inverted arrows to inverted arrows induce adjoint functors of
localisations. -/
theorem exists_adjunction_of_adjoint (hi : IsLocalizationAt (nerveEdges S) i.hom)
    (hj : IsLocalizationAt (nerveEdges T) j.hom) {l : A ⥤ B} {r : B ⥤ A} (adj : l ⊣ r)
    (hlS : ∀ ⦃x y : A⦄ (f : x ⟶ y), S f →
      LB.obj.IsInvertibleEdge (j.hom.app _ (nerve.edgeMk (l.map f)).edge))
    (hrT : ∀ ⦃x y : B⦄ (f : x ⟶ y), T f →
      LA.obj.IsInvertibleEdge (i.hom.app _ (nerve.edgeMk (r.map f)).edge)) :
    ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap l ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap r ≫ i.hom) ∧
          Nonempty (InfinityCat.Adjunction L R) := by
  refine exists_adjunction_of_realised hi hj l r hlS hrT (IsRealised.map i adj.unit)
    (IsRealised.map j adj.counit) (fun Λ s a => ?_) (fun Λ t b => ?_)
  · have h := s.hom.naturality (adj.unit.app a)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h
    simp only [Functor.whiskerRight_app]
    rw [reassoc_of% h, ← Functor.map_comp, adj.left_triangle_components,
      CategoryTheory.Functor.map_id, Category.comp_id]
    infer_instance
  · have h := t.inv.naturality (adj.counit.app b)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h
    simp only [Functor.whiskerRight_app]
    rw [← h, ← Functor.map_comp_assoc, adj.right_triangle_components]
    have hid : IsIso (𝟙 (r.obj b)) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hid) inferInstance

open CobordismGeneral.Localisation in
/-- If moreover the counit is inverted, the right adjoint of the localisations is fully faithful
on homotopy categories. -/
theorem exists_adjunction_fullyFaithful_of_adjoint (hi : IsLocalizationAt (nerveEdges S) i.hom)
    (hj : IsLocalizationAt (nerveEdges T) j.hom) {l : A ⥤ B} {r : B ⥤ A} (adj : l ⊣ r)
    (hlS : ∀ ⦃x y : A⦄ (f : x ⟶ y), S f →
      LB.obj.IsInvertibleEdge (j.hom.app _ (nerve.edgeMk (l.map f)).edge))
    (hrT : ∀ ⦃x y : B⦄ (f : x ⟶ y), T f →
      LA.obj.IsInvertibleEdge (i.hom.app _ (nerve.edgeMk (r.map f)).edge))
    (hc : ∀ b, T (adj.counit.app b)) :
    ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap l ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap r ≫ i.hom) ∧
          ∃ a : InfinityCat.Adjunction L R,
            IsIso a.homotopyCategoryAdjunction.counit := by
  obtain ⟨L, R, hL, hR, ⟨a⟩⟩ := exists_adjunction_of_adjoint hi hj adj hlS hrT
  have := LA.property
  have := LB.property
  have := (nerveQCat A).property
  have := (nerveQCat B).property
  have h₁ : NatEquiv (j.hom ≫ (R.hom ≫ L.hom)) (nerveMap (r ⋙ l) ≫ j.hom) := by
    have e₁ : NatEquiv ((j.hom ≫ R.hom) ≫ L.hom) ((nerveMap r ≫ i.hom) ≫ L.hom) :=
      natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent hR) L.hom
    have e₂ : NatEquiv (nerveMap r ≫ (i.hom ≫ L.hom)) (nerveMap r ≫ (nerveMap l ≫ j.hom)) :=
      natEquiv_comp_left (nerveMap r) (natEquiv_of_areNaturallyEquivalent hL)
    have e₃ : nerveMap (r ⋙ l) ≫ j.hom = nerveMap r ≫ (nerveMap l ≫ j.hom) :=
      Category.assoc (nerveMap r) (nerveMap l) j.hom
    have e₄ : (nerveMap r ≫ i.hom) ≫ L.hom = nerveMap r ≫ (i.hom ≫ L.hom) :=
      Category.assoc (nerveMap r) i.hom L.hom
    have e₅ : (j.hom ≫ R.hom) ≫ L.hom = j.hom ≫ (R.hom ≫ L.hom) := Category.assoc _ _ _
    exact e₅ ▸ e₃ ▸ natEquiv_trans (e₄ ▸ e₁) e₂
  have h₂ : NatEquiv (nerveMap (r ⋙ l) ≫ j.hom) (j.hom ≫ 𝟙 LB.obj) := by
    have e₆ : nerveMap (𝟭 B) ≫ j.hom = j.hom ≫ 𝟙 LB.obj :=
      (Category.id_comp j.hom).trans (Category.comp_id j.hom).symm
    exact e₆ ▸ natEquiv_nerveMap_comp_of_app hj.1 adj.counit hc
  have hRL : AreNaturallyEquivalent (R ≫ L).hom (𝟙 LB : LB ⟶ LB).hom :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hj LB.property (natEquiv_trans h₁ h₂))
  obtain ⟨e⟩ := hRL.nonempty_iso_hoFunctor
  refine ⟨L, R, hL, hR, a, ?_⟩
  have h₃ : (hoFunctor.map (R ≫ L).hom).toFunctor = HoCat.functor R ⋙ HoCat.functor L :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R.hom L.hom)
  have h₄ : (hoFunctor.map (𝟙 LB : LB ⟶ LB).hom).toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_id LB.obj)
  exact a.homotopyCategoryAdjunction.isIso_counit_of_iso
    (eqToIso h₃.symm ≪≫ e ≪≫ eqToIso h₄)

end InfinityCat
