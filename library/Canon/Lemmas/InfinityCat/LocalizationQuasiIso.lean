import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Localisations of categories at quasi-isomorphisms

Let `L` be a localisation of the nerve of a category at a class of morphisms; one exists for every
class. Functors which respect the inverted morphisms pass to the localisations, and maps out of a
localisation are determined by their restrictions. If the class consists of the morphisms which a
functor to complexes takes to quasi-isomorphisms, then homology factors through `L`, so nothing else
is inverted.

## Main results

* `InfinityCat.exists_isLocalization_nerve`, `InfinityCat.exists_functor_of_isLocalization`
* `InfinityCat.areNaturallyEquivalent_of_isLocalization`
* `InfinityCat.invertsEdge_iff_quasiIso`, `InfinityCat.nonempty_homology_iso`
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat

open CobordismGeneral.Localisation

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {W : MorphismProperty A}
  {V : MorphismProperty B} {D D' : SSet.{u + 1}} {L : nerve A ⟶ D} {L' : nerve B ⟶ D'}

section Functors

/-- Every category has a localisation at a class of morphisms. -/
theorem exists_isLocalization_nerve (W : MorphismProperty A) :
    ∃ (D : SSet.{u + 1}) (L : nerve A ⟶ D),
      IsLocalization L {e | W (e : ComposableArrows A 1).hom} := by
  obtain ⟨D, L, hD, hL⟩ := exists_isLocalizationAt (X := nerve A)
    (· ∈ {e | W (e : ComposableArrows A 1).hom})
  exact ⟨D, L, isLocalization_of_isLocalizationAt_mem hL⟩

/-- The identity is the localisation of a category at its isomorphisms. -/
theorem isLocalization_id_isIso (A : Type (u + 1)) [Category.{u} A] :
    IsLocalization (𝟙 (nerve A)) {e | IsIso (e : ComposableArrows A 1).hom} := by
  refine isLocalization_of_isLocalizationAt_mem
    (isLocalizationAt_id_of_invertible fun e he => (invertsEdge_iff (𝟙 _) e).1 ?_)
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso f := he
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)

/-- A localisation inverts the given morphisms. -/
theorem isInvertibleEdge_map_of_isLocalization
    (h : IsLocalization L {e | W (e : ComposableArrows A 1).hom}) {a b : A} (f : a ⟶ b)
    (hf : W f) : IsInvertibleEdge ((nerve.edgeMk f).map L) := by
  have := h.1
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (L.app _ (nerve.edgeMk f).edge)) rfl
    ((invertsEdge_iff L _).2
      ((isLocalizationAt_mem_of_isLocalization h).1 (nerve.edgeMk f).edge hf))

/-- A natural transformation with inverted components becomes a natural equivalence. -/
theorem areNaturallyEquivalent_of_app
    (h : IsLocalization L {e | W (e : ComposableArrows A 1).hom}) {J : Type (u + 1)}
    [Category.{u} J] {F G : J ⥤ A} (τ : F ⟶ G) (hτ : ∀ j, W (τ.app j)) :
    AreNaturallyEquivalent (nerveMap F ≫ L) (nerveMap G ≫ L) := by
  refine ⟨nerveHomotopy τ ≫ L, ?_, ?_, fun x => ?_⟩
  · rw [← Category.assoc, ι₀_nerveHomotopy]
  · rw [← Category.assoc, ι₁_nerveHomotopy]
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_map_of_isLocalization h _ (hτ j))
    refine Eq.trans ?_ (yonedaEquiv_comp _ _).symm
    exact congrArg (L.app _) (component_nerveHomotopy τ j).symm

/-- A functor which respects the inverted morphisms passes to the localisations. -/
theorem exists_functor_of_isLocalization
    (hL : IsLocalization L {e | W (e : ComposableArrows A 1).hom})
    (hL' : IsLocalization L' {e | V (e : ComposableArrows B 1).hom}) (F : A ⥤ B)
    (hF : ∀ {a b : A} (f : a ⟶ b), W f → V (F.map f)) :
    ∃ G : D ⟶ D', AreNaturallyEquivalent (L ≫ G) (nerveMap F ≫ L') := by
  have := hL.1
  have := hL'.1
  obtain ⟨G, hG⟩ := exists_extension (isLocalizationAt_mem_of_isLocalization hL) hL'.1
    (nerveMap F ≫ L') fun e he =>
      (isLocalizationAt_mem_of_isLocalization hL').1 ((nerveMap F).app _ e) (hF _ he)
  exact ⟨G, areNaturallyEquivalent_of_natEquiv hG⟩

/-- Maps out of a localisation are determined by their restrictions. -/
theorem areNaturallyEquivalent_of_isLocalization [Quasicategory D']
    (hL : IsLocalization L {e | W (e : ComposableArrows A 1).hom}) {G G' : D ⟶ D'}
    (h : AreNaturallyEquivalent (L ≫ G) (L ≫ G')) : AreNaturallyEquivalent G G' := by
  have := hL.1
  exact areNaturallyEquivalent_of_natEquiv
    (natEquiv_of_comp (isLocalizationAt_mem_of_isLocalization hL) inferInstance
      (natEquiv_of_areNaturallyEquivalent h))

end Functors

section Homology

variable [Abelian B] {Φ : A ⥤ CochainComplex B ℤ}

/-- An invertible edge of a nerve is an isomorphism. -/
private theorem isIso_homEquiv_of_isInvertibleEdge {E : Type (u + 1)} [Category.{u + 1} E]
    {a b : (nerve E) _⦋0⦌} {e : Edge a b} (h : IsInvertibleEdge e) : IsIso (nerve.homEquiv e) := by
  obtain ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩ := h
  have h₁ : nerve.homEquiv e ≫ nerve.homEquiv g = 𝟙 _ :=
    (nerve.homEquiv_comp cg).trans (nerve.homEquiv_id _)
  have h₂ : nerve.homEquiv l ≫ nerve.homEquiv e = 𝟙 _ :=
    (nerve.homEquiv_comp cl).trans (nerve.homEquiv_id _)
  exact ⟨nerve.homEquiv g, h₁, by
    rw [show nerve.homEquiv g = nerve.homEquiv l from
      (Category.id_comp _).symm.trans (by rw [← h₂, Category.assoc, h₁, Category.comp_id]), h₂]⟩

/-- Homology in each degree factors through the localisation. -/
theorem exists_homology_functor
    (h : IsLocalization L {e | QuasiIso (Φ.map (e : ComposableArrows A 1).hom)}) (n : ℤ) :
    ∃ F : D ⟶ nerve (AsSmall.{u + 1} B), Nonempty (functorOfMap (L ≫ F) ≅
      Φ ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) n ⋙
        (AsSmall.up : B ⥤ AsSmall.{u + 1} B)) := by
  have := h.1
  let W : MorphismProperty A := fun _ _ f => QuasiIso (Φ.map f)
  refine exists_extension_of_isLocalizationAt (W := W)
    (isLocalizationAt_mem_of_isLocalization h) _ fun x y f (hf : QuasiIso (Φ.map f)) => ?_
  have : IsIso (HomologicalComplex.homologyMap (Φ.map f) n) := inferInstance
  exact inferInstanceAs (IsIso (AsSmall.up.map (HomologicalComplex.homologyMap (Φ.map f) n)))

/-- A localisation at the quasi-isomorphisms inverts exactly the quasi-isomorphisms. -/
theorem invertsEdge_iff_quasiIso
    (h : IsLocalization L {e | QuasiIso (Φ.map (e : ComposableArrows A 1).hom)}) {x y : A}
    (φ : x ⟶ y) : InvertsEdge L (ComposableArrows.mk₁ φ) ↔ QuasiIso (Φ.map φ) := by
  have := h.1
  refine ⟨fun hφ => ⟨fun n => ?_⟩, fun hφ => (invertsEdge_iff L _).2
    ((isLocalizationAt_mem_of_isLocalization h).1 (ComposableArrows.mk₁ φ) hφ)⟩
  obtain ⟨F, ⟨e⟩⟩ := exists_homology_functor h n
  have hF : IsIso ((functorOfMap (L ≫ F)).map φ) :=
    isIso_homEquiv_of_isInvertibleEdge (e := (nerve.edgeMk φ).map (L ≫ F))
      (isInvertibleEdge_of_edge_eq (f := (Edge.mk' (L.app _ (ComposableArrows.mk₁ φ))).map F) rfl
        (IsInvertibleEdge.map hφ F))
  have hG := (NatIso.isIso_map_iff e φ).1 hF
  have := Functor.map_isIso AsSmall.down ((Φ ⋙ HomologicalComplex.homologyFunctor B
    (ComplexShape.up ℤ) n ⋙ (AsSmall.up : B ⥤ AsSmall.{u + 1} B)).map φ)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact this

/-- Objects joined to one vertex of the localisation by invertible edges have isomorphic
homology. -/
theorem nonempty_homology_iso
    (h : IsLocalization L {e | QuasiIso (Φ.map (e : ComposableArrows A 1).hom)}) {x y : A}
    {v : D _⦋0⦌} {e : Edge v (L.app _ (nerveEquiv.symm x))} (he : IsInvertibleEdge e)
    {e' : Edge v (L.app _ (nerveEquiv.symm y))} (he' : IsInvertibleEdge e') (n : ℤ) :
    Nonempty ((Φ.obj x).homology n ≅ (Φ.obj y).homology n) := by
  obtain ⟨F, ⟨t⟩⟩ := exists_homology_functor h n
  have := isIso_homEquiv_of_isInvertibleEdge (IsInvertibleEdge.map he F)
  have := isIso_homEquiv_of_isInvertibleEdge (IsInvertibleEdge.map he' F)
  exact ⟨AsSmall.down.mapIso ((t.app x).symm ≪≫ (asIso (nerve.homEquiv (e.map F))).symm ≪≫
    asIso (nerve.homEquiv (e'.map F)) ≪≫ t.app y)⟩

end Homology

end InfinityCat
