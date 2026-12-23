import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Localisations along deformations

Let `r : A ⥤ B` and `s : B ⥤ A` be functors that respect classes `T` and `S` of morphisms, with
natural transformations `𝟭 A ⟶ r ⋙ s` in `T` and `𝟭 B ⟶ s ⋙ r` in `S`.  A localisation of the
nerve of `B` at `S`, composed with the nerve of `r`, is then a localisation of the nerve of `A` at
`T`.  The case of interest is a subcategory with a functorial replacement.

## Main results

* `InfinityCat.isLocalizationAt_nerveMap_comp_of_natEquiv`.
* `InfinityCat.isLocalizationAt_nerveMap_comp_of_deformation`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

/-- The edges of the nerve of a category that are morphisms in a given class. -/
def nerveEdges (T : MorphismProperty A) : (nerve A) _⦋1⦌ → Prop :=
  fun e => T (e : ComposableArrows A 1).hom

/-- A natural transformation with components in a class inverted by a map out of the nerve of a
category becomes a natural equivalence after that map. -/
theorem natEquiv_nerveMap_comp_of_app {L : SSet.{max u v}} [Quasicategory L]
    {loc : nerve A ⟶ L} {T : MorphismProperty A}
    (hloc : ∀ e, nerveEdges T e → L.IsInvertibleEdge (loc.app _ e))
    {F G : B ⥤ A} (η : F ⟶ G) (hη : ∀ b, T (η.app b)) :
    NatEquiv (nerveMap F ≫ loc) (nerveMap G ≫ loc) := by
  refine CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
    ⟨nerveHomotopy η ≫ loc, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_nerveHomotopy_assoc]
  · rw [ι₁_nerveHomotopy_assoc]
  · obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
    refine CobordismGeneral.Localisation.isInvertibleEdge_mk' ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy η b]
    exact hloc _ (hη b)

open CobordismGeneral.Localisation in
/-- A localisation of the nerve of `B` at `S`, composed with the nerve of a functor `r : A ⥤ B`,
is a localisation of the nerve of `A` at `T`, if both functors `r` and `s : B ⥤ A` respect the
classes and the composites become naturally equivalent to the identities after every map that
inverts the classes. -/
theorem isLocalizationAt_nerveMap_comp_of_natEquiv {D : SSet.{max u v}} [Quasicategory D]
    {S : MorphismProperty B} {T : MorphismProperty A} {loc : nerve B ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges S) loc) (r : A ⥤ B) (s : B ⥤ A)
    (hr : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), T f → S (r.map f))
    (hs : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), S f → T (s.map f))
    (hA : ∀ (L : SSet.{max u v}) [Quasicategory L] (i : nerve A ⟶ L),
      (∀ e, nerveEdges T e → L.IsInvertibleEdge (i.app _ e)) →
        NatEquiv i (nerveMap r ≫ nerveMap s ≫ i))
    (hB : NatEquiv loc (nerveMap s ≫ nerveMap r ≫ loc)) :
    IsLocalizationAt (nerveEdges T) (nerveMap r ≫ loc) := by
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt (nerveEdges T)
  have : Quasicategory L := hL
  have hrT : ∀ e, nerveEdges T e → D.IsInvertibleEdge ((nerveMap r ≫ loc).app _ e) :=
    fun e he => hloc.1 _ (hr _ he)
  have hsS : ∀ e, nerveEdges S e → L.IsInvertibleEdge ((nerveMap s ≫ i).app _ e) :=
    fun e he => hi.1 _ (hs _ he)
  obtain ⟨e, he⟩ := exists_extension hi ‹Quasicategory D› (nerveMap r ≫ loc) hrT
  obtain ⟨g, hg⟩ := exists_extension hloc hL (nerveMap s ≫ i) hsS
  have hA' : NatEquiv (i ≫ 𝟙 L) (nerveMap r ≫ nerveMap s ≫ i) := by
    rw [Category.comp_id]
    exact hA L i hi.1
  have hB' : NatEquiv (loc ≫ 𝟙 D) (nerveMap s ≫ nerveMap r ≫ loc) := by
    rw [Category.comp_id]
    exact hB
  have hLL : NatEquiv (e ≫ g) (𝟙 L) := by
    refine natEquiv_of_comp hi hL (natEquiv_trans ?_ (natEquiv_symm hA'))
    rw [← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right he g) ?_
    rw [Category.assoc]
    exact natEquiv_comp_left _ hg
  have hDD : NatEquiv (g ≫ e) (𝟙 D) := by
    refine natEquiv_of_comp hloc ‹Quasicategory D› (natEquiv_trans ?_ (natEquiv_symm hB'))
    rw [← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right hg e) ?_
    rw [Category.assoc]
    exact natEquiv_comp_left _ he
  exact isLocalizationAt_of_natEquiv inferInstance ‹Quasicategory D›
    (isLocalizationAt_comp_of_isEquivalence hi
      ⟨hL, ‹Quasicategory D›, g, areNaturallyEquivalent_of_natEquiv (natEquiv_symm hLL),
        areNaturallyEquivalent_of_natEquiv hDD⟩) he

/-- A localisation of the nerve of `B` at `S`, composed with the nerve of a functor `r : A ⥤ B`,
is a localisation of the nerve of `A` at `T`, if `r` has a section up to natural transformations
in the two classes and both functors respect the classes. -/
theorem isLocalizationAt_nerveMap_comp_of_deformation {D : SSet.{max u v}} [Quasicategory D]
    {S : MorphismProperty B} {T : MorphismProperty A} {loc : nerve B ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges S) loc) (r : A ⥤ B) (s : B ⥤ A)
    (hr : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), T f → S (r.map f))
    (hs : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), S f → T (s.map f))
    (α : 𝟭 A ⟶ r ⋙ s) (hα : ∀ a, T (α.app a)) (β : 𝟭 B ⟶ s ⋙ r) (hβ : ∀ b, S (β.app b)) :
    IsLocalizationAt (nerveEdges T) (nerveMap r ≫ loc) :=
  isLocalizationAt_nerveMap_comp_of_natEquiv hloc r s hr hs
    (fun L _ i hi => by
      have h := natEquiv_nerveMap_comp_of_app (loc := i) hi α hα
      exact h)
    (by
      have h := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 β hβ
      exact h)

end InfinityCat
