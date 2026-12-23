import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.Descent.AdjointFromInitial
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.FullInclusionFullyFaithful
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.UniversalArrowCancellation

/-!
# Composition with a fully faithful functor

An invertible arrow to a value of a fully faithful functor is universal.  So a fully faithful
functor that reaches every object up to equivalence has a left adjoint with invertible unit, and
is an equivalence.  Hence every fully faithful functor is an equivalence followed by the inclusion
of a full subcategory, and composition with it is fully faithful on the functors out of any
simplicial set.

## Main results

* `InfinityCat.isEquivalence_of_isFullyFaithful`: a fully faithful functor that reaches every
  object is an equivalence.
* `InfinityCat.isFullyFaithful_ihom_map`: composition with a fully faithful functor is fully
  faithful.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
  (hF : SSet.Quasicategory.IsFullyFaithful F)

include hF

/-- An invertible arrow to a value of a fully faithful functor is universal. -/
theorem isUniversalArrow_of_isFullyFaithful {d : D _⦋0⦌} {c : C _⦋0⦌} {e : Edge d (F.app _ c)}
    (he : IsInvertibleEdge e) : IsUniversalArrow F e :=
  IsUniversalArrow.precomp_of_isHomotopyEquivalence (H := F) (K := 𝟙 D) (d := c) (hF c)
    ((RepresentableExamples.isUniversalArrow_iso (Iso.refl D) d).of_isInvertibleEdge
      (d' := F.app _ c) e he (Edge.CompStruct.idComp e))

/-- A fully faithful functor detects invertible edges. -/
theorem isInvertibleEdge_of_map_of_isFullyFaithful {x y : C _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map F)) : IsInvertibleEdge e := by
  have := full_mapHomotopyCategory_of_isFullyFaithful hF
  have := faithful_mapHomotopyCategory_of_isFullyFaithful hF
  have : IsIso ((mapHomotopyCategory ((truncation 2).map F)).map
      (HomotopyCategory.homMk e.toTruncated)) := (isInvertibleEdge_iff_isIso_class _).1 he
  exact (isInvertibleEdge_iff_isIso_class _).2
    (isIso_of_reflects_iso _ (mapHomotopyCategory ((truncation 2).map F)))

/-- **A fully faithful functor that reaches every object up to equivalence is an equivalence.** -/
theorem isEquivalence_of_isFullyFaithful
    (hs : ∀ d : D _⦋0⦌, ∃ (c : C _⦋0⦌) (e : Edge d (F.app _ c)), IsInvertibleEdge e) :
    IsEquivalence F := by
  let G : (⟨C, ‹_›⟩ : SSet.QCat.{u}) ⟶ ⟨D, ‹_›⟩ := ObjectProperty.homMk F
  obtain ⟨_, adj, h⟩ := exists_adjunction_of_invertible_initial G fun d =>
    have ⟨c, e, he⟩ := hs d
    ⟨c, e, underObjects.isStronglyInitial_of_isUniversalArrow
      (isUniversalArrow_of_isFullyFaithful hF he), he⟩
  exact adj.isEquivalence_right_of_unit h fun _ _ e =>
    isInvertibleEdge_of_map_of_isFullyFaithful hF e

/-- **Composition with a fully faithful functor is fully faithful** on the functors out of a
simplicial set. -/
theorem isFullyFaithful_ihom_map (K : SSet.{u}) :
    SSet.Quasicategory.IsFullyFaithful ((ihom K).map F) := by
  let T : Set (D _⦋0⦌) := {d | ∃ (c : C _⦋0⦌) (e : Edge d (F.app _ c)), IsInvertibleEdge e}
  have hT (c : C _⦋0⦌) : F.app _ c ∈ T := ⟨c, Edge.id _, isInvertibleEdge_id _⟩
  have hι : IsFullInclusion (fullSubcomplex D T).ι := isFullInclusion_infinityCat_fullSubcomplex T
  let F' : C ⟶ (fullSubcomplex D T : SSet.{u}) := Subcomplex.lift F (range_le_fullSubcomplex F hT)
  have hF' : F' ≫ (fullSubcomplex D T).ι = F := Subcomplex.lift_ι _ _
  have he : IsEquivalence F' := isEquivalence_of_isFullyFaithful
    (isFullyFaithful_of_comp_fullInclusion hι (by rwa [hF'])) fun d => by
      obtain ⟨c, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 d.2
      exact ⟨c, Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
        ((vertex_mem_fullSubcomplex_iff _).1 d.2) (hT c)⟩ (Subtype.ext e.src_eq)
        (Subtype.ext e.tgt_eq), Generation.isInvertibleEdge_of_isFullInclusion hι _ he⟩
  have hK := (isFullyFaithful_iff_infinityCat _).2
    (he.ihom_map K).isFullyFaithful_mapSpace
  rw [← hF', CategoryTheory.Functor.map_comp]
  exact isFullyFaithful_comp_fullInclusion hK (hι.ihom K)

end InfinityCat
