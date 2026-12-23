import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful

/-!
# Universal arrows in full parts

A full inclusion of quasicategories is fully faithful, and fully faithful functors carry universal
arrows to universal arrows to the composite.

## Main results

* `LanglandsSpectral.isFullyFaithful_of_isFullInclusion`: full inclusions are fully faithful.
* `LanglandsSpectral.isUniversalArrow_map_fullyFaithful`: universal arrows are carried along.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace LanglandsSpectral

variable {S X : SSet.{u}}

/-- A full inclusion into a quasicategory is fully faithful on mapping spaces. -/
theorem isFullyFaithful_of_isFullInclusion [Quasicategory X] {i : S ⟶ X}
    (hi : IsFullInclusion i) : InfinityCat.IsFullyFaithful i := by
  let Q : Set (X _⦋0⦌) := Set.range (i.app _)
  let g : S ⟶ (InfinityCat.fullSubcomplex X Q : SSet.{u}) :=
    Subcomplex.lift i (range_le_fullSubcomplex i fun s => ⟨s, rfl⟩)
  obtain ⟨h, hh⟩ := hi.exists_lift (InfinityCat.fullSubcomplex X Q).ι fun t =>
    (vertex_mem_fullSubcomplex_iff _).1 t.2
  have := hi.mono
  have : IsIso g := ⟨h, (cancel_mono i).1 (by
    rw [Category.assoc, hh, Subcomplex.lift_ι, Category.id_comp]),
    (cancel_mono (InfinityCat.fullSubcomplex X Q).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, hh, Category.id_comp])⟩
  exact isFullyFaithful_of_lifting g (Subcomplex.lift_ι _ _) fun _ _ => inferInstance

/-- A fully faithful functor carries universal arrows to universal arrows to the composite. -/
theorem isUniversalArrow_map_fullyFaithful {V W Z : SSet.{u}} [Quasicategory V] [Quasicategory W]
    [Quasicategory Z] {G : Z ⟶ W} {H : W ⟶ V} {c : W _⦋0⦌} {d : Z _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : InfinityCat.IsUniversalArrow G e)
    (hH : InfinityCat.IsFullyFaithful H) :
    InfinityCat.IsUniversalArrow (c := H.app _ c) (d := d) (G ≫ H) (e.map H) := by
  intro y
  obtain ⟨φ, ⟨σ, h₂, h₀, h₁⟩, hφ⟩ := he y
  refine ⟨φ ≫ mapSpaceMap H c (G.app _ y), ⟨σ ≫ H, ?_, ?_, ?_⟩,
    MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
      ((IsHomotopyEquivalence.isWeakEquivalence hφ).comp
        (IsHomotopyEquivalence.isWeakEquivalence (isFullyFaithful_iff.1 hH _ _)))⟩
  · rw [reassoc_of% h₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [reassoc_of% h₀]
  · rw [reassoc_of% h₁]
    exact ((comp_whiskerRight_assoc _ _ _ _).trans (congrArg (φ ▷ _ ≫ ·)
      (whiskerRight_mapSpaceMap_comp_eval H c (G.app _ y)))).symm

end LanglandsSpectral
