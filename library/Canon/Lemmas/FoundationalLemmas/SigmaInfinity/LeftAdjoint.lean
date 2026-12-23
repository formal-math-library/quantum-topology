import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The left adjoint of `Ω^∞`

If spaces have small limits and small fillers and each of the simplicial sets of objects under a
space in `Ω^∞` has a small weakly initial set, then `Ω^∞` has a left adjoint, by the adjoint
functor theorem.  Every left adjoint preserves small colimits, and two left adjoints of one
functor are naturally equivalent (Lurie, *Higher topos theory*, Propositions 5.2.3.5 and
5.2.6.2).

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isLeftAdjoint_omegaInfinity`: the left adjoint exists.
* `FoundationalLemmas.SigmaInfinity.preservesSmallColimits_of_isLeftAdjoint`: left adjoints
  preserve small colimits.
* `FoundationalLemmas.SigmaInfinity.areNaturallyEquivalent_of_isLeftAdjoint`: left adjoints are
  unique up to natural equivalence.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas.SigmaInfinity

open InfinityCat.TwoCells

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {C D : SSet.{v}} [Quasicategory C] [Quasicategory D]

/-- A left adjoint preserves small colimits. -/
theorem preservesSmallColimits_of_isLeftAdjoint {F : C ⟶ D} {G : D ⟶ C}
    (h : InfinityCat.IsLeftAdjoint F G) : PreservesSmallColimits.{w} F := by
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := ⟨C, inferInstance⟩)
    (D := ⟨D, inferInstance⟩) (F := ObjectProperty.homMk F) (G := ObjectProperty.homMk G) h
  exact InfinityCat.preservesSmallColimits_of_adjunction adj

/-- Two left adjoints of one functor are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isLeftAdjoint {F F' : C ⟶ D} {G : D ⟶ C}
    (h : InfinityCat.IsLeftAdjoint F G) (h' : InfinityCat.IsLeftAdjoint F' G) :
    InfinityCat.AreNaturallyEquivalent F F' := by
  let c : SSet.QCat.{v} := ⟨C, inferInstance⟩
  let d : SSet.QCat.{v} := ⟨D, inferInstance⟩
  let f : c ⟶ d := ObjectProperty.homMk F
  let f' : c ⟶ d := ObjectProperty.homMk F'
  let g : d ⟶ c := ObjectProperty.homMk G
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory f g).1
    (InfinityCat.IsLeftAdjoint.nonempty_adjunction h)
  obtain ⟨a'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory f' g).1
    (InfinityCat.IsLeftAdjoint.nonempty_adjunction h')
  let i : f ≅ f' := (Bicategory.conjugateIsoEquiv a' a).symm (Iso.refl g)
  obtain ⟨e, e₀, e₁, he⟩ := exists_twoCell_eq i.hom
  have : IsIso (twoCell e e₀ e₁) := he ▸ i.isIso_hom
  exact ⟨e, e₀, e₁, isInvertibleTransformation_of_isIso_twoCell e e₀ e₁⟩

/-- **`Ω^∞` has a left adjoint** when spaces have small limits and small fillers and the objects
under each space in it have a small weakly initial set. -/
theorem exists_isLeftAdjoint_omegaInfinity
    (hlim : ∀ (L : SSet.{w + 1}), (∀ n, Small.{w} (L.obj n)) →
      ∀ p : L ⟶ infinityCategoryOfSpaces.{w},
        ∃ (c : L ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w}) (y : infinityCategoryOfSpaces.{w} _⦋0⦌),
          ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (hfill : InfinityCat.HasSmallFillers.{w} infinityCategoryOfSpaces.{w})
    (hsol : ∀ c : infinityCategoryOfSpaces.{w} _⦋0⦌,
      ∃ S : Set ((InfinityCat.underObjects InfinityFoundations.omegaInfinity.{w} c) _⦋0⦌),
        Small.{w} S ∧ ∀ x, ∃ y ∈ S, Nonempty (Edge y x)) :
    ∃ L : infinityCategoryOfSpaces.{w} ⟶ InfinityFoundations.spectra.{w},
      InfinityCat.IsLeftAdjoint L InfinityFoundations.omegaInfinity := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory InfinityFoundations.spectra.{w} := InfinityFoundations.quasicategory_spectra
  obtain ⟨L, hL⟩ := InfinityCat.exists_isLeftAdjoint_of_underObjects
    (C := ⟨infinityCategoryOfSpaces.{w}, inferInstance⟩)
    (D := ⟨InfinityFoundations.spectra.{w}, inferInstance⟩)
    (ObjectProperty.homMk InfinityFoundations.omegaInfinity) fun c => by
      obtain ⟨S, hS, hx⟩ := hsol c
      exact InfinityCat.exists_isStronglyInitial_of_weaklyInitial hfill
        (hasSmallFillers_spectra hfill) (hasSmallLimits_spectra hlim)
        (preservesSmallLimits_omegaInfinity hlim) S hx
  exact ⟨L.hom, hL⟩

end FoundationalLemmas.SigmaInfinity
