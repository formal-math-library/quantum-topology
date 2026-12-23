import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.FullPart
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Categories of functors with initial values are contractible

Functors into a quasicategory all of whose values are initial are unique up to a contractible
choice.  So a map between two inhabited full subcategories of functor categories in which all
functors have initial values is an equivalence.  This is how functor categories between
categories without non-zero functors are compared.

## Main results

* `InfinityCat.trivialFibrations_toUnit_initialValued`: such a full subcategory is contractible.
* `InfinityCat.isEquivalence_of_initialValued`: a map between two of them is an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A B E : SSet.{u}}

/-- An inhabited full subcategory of a functor category whose functors have initial values
is contractible. -/
theorem trivialFibrations_toUnit_initialValued [Quasicategory E]
    {P : Set (((ihom A).obj E) _⦋0⦌)} (hne : P.Nonempty)
    (hP : ∀ F ∈ P, ∀ a, IsHomInitial E (((homVertexEquiv A E).symm F).app _ a)) :
    trivialFibrations (stdSimplex.isTerminalObj₀.from
      (fullSubcomplex ((ihom A).obj E) P : SSet.{u})) := by
  let S : A.Subcomplex := ⊥
  let π := (MonoidalClosed.pre S.ι).app E
  have hT : IsTerminal ((ihom (S : SSet.{u})).obj E) :=
    isTerminalIhomOfIsInitial SSet.Subcomplex.isInitialBot E
  have : IsIso (stdSimplex.isTerminalObj₀.from ((ihom (S : SSet.{u})).obj E)) :=
    (hT.uniqueUpToIso stdSimplex.isTerminalObj₀).isIso_hom
  obtain ⟨F₀, hF₀⟩ := hne
  have h : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((fullSubcomplex ((ihom A).obj E) P).ι ≫ π) := by
    refine fun n => hasLiftingProperty_fullSubcomplex_of_isInitialOver (fun F hF => ?_)
      (fun c => ⟨F₀, hF₀, ?_⟩) n
    · have := isInitialExtension_of_isStronglyInitial (S := S)
        (z := (homVertexEquiv A E).symm F)
        fun m b _ => isStronglyInitial_of_isHomInitial (hP F hF _)
      rwa [IsInitialExtension, Equiv.apply_symm_apply] at this
    · exact SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
  have hι : trivialFibrations ((fullSubcomplex ((ihom A).obj E) P).ι ≫ π) := by
    rw [trivialFibrations, rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact h n
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (((fullSubcomplex ((ihom A).obj E) P).ι ≫ π) ≫ stdSimplex.isTerminalObj₀.from _)]
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ hι
    (MorphismProperty.of_isIso _ _)

/-- A map between two inhabited full subcategories of functors with initial values is an
equivalence. -/
theorem isEquivalence_of_initialValued [Quasicategory E]
    {P : Set (((ihom A).obj E) _⦋0⦌)} {Q : Set (((ihom B).obj E) _⦋0⦌)}
    (hne : P.Nonempty) (hne' : Q.Nonempty)
    (hP : ∀ F ∈ P, ∀ a, IsHomInitial E (((homVertexEquiv A E).symm F).app _ a))
    (hQ : ∀ F ∈ Q, ∀ b, IsHomInitial E (((homVertexEquiv B E).symm F).app _ b))
    (R : (fullSubcomplex ((ihom A).obj E) P : SSet.{u}) ⟶ fullSubcomplex ((ihom B).obj E) Q) :
    IsEquivalence R := by
  obtain ⟨F₀, hF₀⟩ := id hne
  refine ⟨quasicategory_fullSubcomplex _, quasicategory_fullSubcomplex _,
    SSet.const ⟨F₀, (vertex_mem_fullSubcomplex_iff _).2 hF₀⟩, ?_, ?_⟩
  · exact areNaturallyEquivalent_of_comp_eq (trivialFibrations_toUnit_initialValued hne hP)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact areNaturallyEquivalent_of_comp_eq (trivialFibrations_toUnit_initialValued hne' hQ)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

end InfinityCat
