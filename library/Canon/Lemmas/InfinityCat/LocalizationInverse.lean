import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Equivalences of localisations from inverse functors

Let `r : A ⥤ B` and `s : B ⥤ A` respect classes `T` and `S` of morphisms, and suppose that both
composites are naturally equivalent to the identity after localising.  Then the localisations of
the nerve of `A` at `T` and of the nerve of `B` at `S` are equivalent, compatibly with `r`.

## Main results

* `InfinityCat.exists_isEquivalence_of_inverse_functors`.
-/

universe v u

open CategoryTheory Simplicial SSet

noncomputable section

namespace InfinityCat

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

open CobordismGeneral.Localisation in
/-- Functors that respect the classes and are inverse up to natural equivalence after localising
give an equivalence of the localisations. -/
theorem exists_isEquivalence_of_inverse_functors {L D : SSet.{max u v}} [Quasicategory L]
    [Quasicategory D] {T : MorphismProperty A} {S : MorphismProperty B} {i : nerve A ⟶ L}
    {loc : nerve B ⟶ D} (hi : IsLocalizationAt (nerveEdges T) i)
    (hloc : IsLocalizationAt (nerveEdges S) loc) (r : A ⥤ B) (s : B ⥤ A)
    (hr : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), T f → S (r.map f))
    (hs : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), S f → T (s.map f))
    (hA : NatEquiv (nerveMap (r ⋙ s) ≫ i) i) (hB : NatEquiv (nerveMap (s ⋙ r) ≫ loc) loc) :
    ∃ e : L ⟶ D, IsEquivalence e ∧ NatEquiv (i ≫ e) (nerveMap r ≫ loc) := by
  have hrT : ∀ e, nerveEdges T e → D.IsInvertibleEdge ((nerveMap r ≫ loc).app _ e) :=
    fun e he => hloc.1 _ (hr _ he)
  have hsS : ∀ e, nerveEdges S e → L.IsInvertibleEdge ((nerveMap s ≫ i).app _ e) :=
    fun e he => hi.1 _ (hs _ he)
  obtain ⟨e, he⟩ := exists_extension hi ‹Quasicategory D› (nerveMap r ≫ loc) hrT
  obtain ⟨g, hg⟩ := exists_extension hloc ‹Quasicategory L› (nerveMap s ≫ i) hsS
  have hLL : NatEquiv (e ≫ g) (𝟙 L) := by
    refine natEquiv_of_comp hi ‹Quasicategory L› ?_
    rw [Category.comp_id, ← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right he g) ?_
    rw [Category.assoc]
    refine natEquiv_trans (natEquiv_comp_left _ hg) ?_
    exact hA
  have hDD : NatEquiv (g ≫ e) (𝟙 D) := by
    refine natEquiv_of_comp hloc ‹Quasicategory D› ?_
    rw [Category.comp_id, ← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right hg e) ?_
    rw [Category.assoc]
    refine natEquiv_trans (natEquiv_comp_left _ he) ?_
    exact hB
  exact ⟨e, ⟨‹Quasicategory L›, ‹Quasicategory D›, g,
    areNaturallyEquivalent_of_natEquiv (natEquiv_symm hLL),
    areNaturallyEquivalent_of_natEquiv hDD⟩, he⟩

end InfinityCat
