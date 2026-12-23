import Canon.Lemmas.CategoryTheory.Bicategory.WhiskerRightUnit
import Canon.Lemmas.InfinityCat.LocalizationAdjunction
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Morphisms that a localisation does not change

Let `L` be a localisation of the nerve of a category `A` at a class `W` of morphisms.  Let
`π : A ⥤ D` invert `W`, and let `η` be a natural transformation from the identity of `A` to
`π ⋙ c` for some functor `c : D ⥤ A`.  The objects `a` at which `η` is invertible then have the
same maps in `A` as in the localisation, coherently in families: for two functors to the nerve of
`A` of which the second has such values, the natural transformations between them are those between
their composites with `L`.

## Main results

* `InfinityCat.whiskerRight_bijective_of_isLocalizationAt`: the bijection.
-/

universe v u

open CategoryTheory Bicategory SSet Simplicial

namespace InfinityCat

open TwoCells CobordismGeneral.Localisation

attribute [local instance] TwoCells.homCategoryQCat

variable {A D : Type u} [Category.{v} A] [Category.{v} D] {W : MorphismProperty A}
  {C K : SSet.QCat.{max u v}} {L : nerveQCat A ⟶ C}

/-- The 2-cell of a natural transformation `η` is invertible on a functor `b` to the nerve when `η`
is invertible at the values of `b`. -/
theorem isIso_whiskerLeft_nerveTwoCell {F G : A ⥤ D} (η : F ⟶ G) {b : K ⟶ nerveQCat A}
    (hb : ∀ k : K.obj _⦋0⦌, ∃ a, b.hom.app _ k = qcatVertex a ∧ IsIso (η.app a)) :
    IsIso (b ◁ nerveTwoCell η) := by
  have := (nerveQCat D).property
  refine (isIso_iff_forall_app _).2 fun k => ?_
  obtain ⟨a, ha, hi⟩ := hb k
  refine (Iff.of_eq (congrArg (fun z => IsIso z) ((toHo_whiskerLeft_app b _ k).trans
    (toHo_nerveTwoCell_app η _)))).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_)
  refine (congrArg (nerveQCat D).obj.IsInvertibleEdge ?_).mp
    ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_edgeMk_of_isIso (η.app a)))
  exact (component_nerveHomotopy η a).symm.trans (congrArg (fun z => SSet.yonedaEquiv
    (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ nerveHomotopy η)) ha.symm)

/-- Let `π` invert `W` and let `η` be a natural transformation from the identity to `π ⋙ c`. A
localisation at `W` is bijective on the 2-cells to a functor `b` at whose values `η` is
invertible. -/
theorem whiskerRight_bijective_of_isLocalizationAt (hL : IsLocalizationAt (nerveEdges W) L.hom)
    {π : A ⥤ D} {c : D ⥤ A} (η : 𝟭 A ⟶ π ⋙ c) (hπ : W.IsInvertedBy π) {a b : K ⟶ nerveQCat A}
    (hb : ∀ k : K.obj _⦋0⦌, ∃ a, b.hom.app _ k = qcatVertex a ∧ IsIso (η.app a)) :
    Function.Bijective fun m : a ⟶ b => m ▷ L := by
  have := C.property
  have := (nerveQCat A).property
  have := (nerveQCat D).property
  obtain ⟨p', hp'⟩ := exists_extension hL (nerveQCat D).property (nerveMap π) fun e he => by
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have : IsIso (π.map f) := hπ f he
    refine (congrArg (nerve D).IsInvertibleEdge ?_).mp
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_edgeMk_of_isIso (π.map f)))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨e⟩ := nonempty_iso_of_areNaturallyEquivalent
    (f := L ≫ (ObjectProperty.homMk p' : C ⟶ nerveQCat D)) (g := nerveQCatMap π)
    (areNaturallyEquivalent_of_natEquiv hp')
  let s : nerveQCat D ⟶ nerveQCat A := nerveQCatMap c
  let u : 𝟙 (nerveQCat A) ⟶ nerveQCatMap π ≫ s := nerveTwoCell η
  obtain ⟨η', hη'⟩ := (whiskerLeft_bijective_of_isLocalizationAt hL (𝟙 C)
    ((ObjectProperty.homMk p' : C ⟶ nerveQCat D) ≫ s ≫ L)).2
    ((ρ_ L).hom ≫ (λ_ L).inv ≫ u ▷ L ≫ (α_ (nerveQCatMap π) s L).hom ≫
      e.inv ▷ (s ≫ L) ≫ (α_ L _ (s ≫ L)).hom)
  have : IsIso (b ◁ u) := isIso_whiskerLeft_nerveTwoCell η hb
  exact Bicategory.whiskerRight_bijective_of_unit e u η' hη'

end InfinityCat
