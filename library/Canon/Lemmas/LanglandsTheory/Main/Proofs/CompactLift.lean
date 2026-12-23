import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallModel
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.LanglandsTheory.Main.Proofs.ExtensionUnique

/-!
# Lifts of functors out of compactly generated categories to an Ind-completion

A compactly generated infinity-category is the Ind-completion of a small set of compact objects.
So a functor out of it that preserves filtered colimits and carries these into a full subcategory
lifts to any Ind-completion of that subcategory, over the ambient category.  The lift is an
equivalence as soon as it is fully faithful on the generators and their images generate.  This is
the step from the coarse Langlands functor, whose values on compact objects are coherent with
nilpotent support, to the functor into ind-coherent sheaves.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.6;
Lurie, *Higher topos theory*, Proposition 5.3.5.11.

## Main results

* `LanglandsTheory.exists_small_isIndCompletion_of_isCompactlyGenerated`
* `LanglandsTheory.exists_lift_indCompletion`
-/

universe w

open CategoryTheory Simplicial Opposite SSet InfinityCat
open scoped Cardinal

namespace LanglandsTheory

variable {D : SSet.{w + 1}}

/-- A compactly generated infinity-category is the Ind-completion of an essentially small full
subcategory of compact objects. -/
theorem exists_small_isIndCompletion_of_isCompactlyGenerated
    (hD : InfinityCat.IsCompactlyGenerated.{w} D) :
    ∃ S : Set (D _⦋0⦌), (∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s) ∧
      IsIndCompletion.{w} (InfinityCat.fullSubcomplex D S).ι ∧
        ∃ (J : SSet.{w + 1}) (_ : ∀ n, Small.{w} (J.obj n))
          (φ : J ⟶ (InfinityCat.fullSubcomplex D S : SSet.{w + 1})),
          InfinityCat.IsEquivalence φ := by
  obtain ⟨_, hcol, hsmall, S, hS, hc, hgen⟩ := hD
  have : Quasicategory (InfinityCat.fullSubcomplex D S : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex _
  refine ⟨S, hc, ⟨inferInstance, inferInstance, fun K hK p _ => hcol K hK p, ?_, fun a =>
    hc _ ((vertex_mem_fullSubcomplex_iff _).1 a.2), fun P hP hcl x => ?_⟩, ?_⟩
  · exact (isFullyFaithful_fullSubcomplex_ι S).toQuasicategory
  · obtain ⟨K, hK, p, c, hf, hp, hcc, rfl⟩ := hgen x
    exact hcl K hK p c hf hcc fun k => hP ⟨p.app _ k, (vertex_mem_fullSubcomplex_iff _).2 (hp k)⟩
  · have := hS
    let T : Set ((InfinityCat.fullSubcomplex D S : SSet.{w + 1}) _⦋0⦌) :=
      Set.range fun s : S => ⟨s.1, (vertex_mem_fullSubcomplex_iff _).2 s.2⟩
    have : Small.{w} T := small_range _
    refine exists_small_model ((hasSmallFillers_of_locallySmall hsmall).fullSubcomplex _)
      T fun c => ?_
    exact ⟨c, ⟨⟨c.1, (vertex_mem_fullSubcomplex_iff _).1 c.2⟩, rfl⟩, ⟨Iso.refl _⟩⟩

variable {X I : SSet.{w + 1}}

/-- **Lifting to an Ind-completion.**  A functor that preserves filtered colimits and carries the
compact generators into the full subcategory `C` lifts to an Ind-completion of `C` over the target;
the lift is an equivalence if on the generators it is fully faithful and its values generate. -/
theorem exists_lift_indCompletion {S : Set (D _⦋0⦌)}
    (hS : IsIndCompletion.{w} (InfinityCat.fullSubcomplex D S).ι) {J : SSet.{w + 1}}
    [∀ n, Small.{w} (J.obj n)] {φ : J ⟶ (InfinityCat.fullSubcomplex D S : SSet.{w + 1})}
    (hφ : InfinityCat.IsEquivalence φ) [Quasicategory X] (hX : HasFilteredColimits.{w} X)
    {C : X.Subcomplex} {j : (C : SSet.{w + 1}) ⟶ I} (hj : IsIndCompletion.{w} j) {Ψ : I ⟶ X}
    (hΨ : InfinityCat.PreservesFilteredColimits.{w} Ψ)
    (hjΨ : AreNaturallyEquivalent (j ≫ Ψ) C.ι)
    {c : D ⟶ X} (hc : InfinityCat.PreservesFilteredColimits.{w} c)
    {f : (InfinityCat.fullSubcomplex D S : SSet.{w + 1}) ⟶ (C : SSet.{w + 1})}
    (hf : f ≫ C.ι = (InfinityCat.fullSubcomplex D S).ι ≫ c) :
    ∃ E : D ⟶ I, InfinityCat.PreservesFilteredColimits.{w} E ∧
      AreNaturallyEquivalent (E ≫ Ψ) c ∧
      (InfinityCat.IsFullyFaithful (f ≫ j) →
        GeneratesUnderFilteredColimits.{w} (Set.range ((f ≫ j).app (op ⦋0⦌))) →
          InfinityCat.IsEquivalence E) := by
  obtain ⟨_, _, hD, hff, hcpt, hgen⟩ := id hS
  obtain ⟨_, _, hI, -, hjc, -⟩ := id hj
  obtain ⟨E, hE⟩ := hS.exists_isFilteredExtension hφ (fun K hK hfil p => hI K hK p hfil) (f ≫ j)
  refine ⟨E, hE.1, areNaturallyEquivalent_of_restriction hφ hS hX
    (fun K hK p k hfil hk => (hE.1 K hK p k hfil hk).comp fun k₁ hk₁ => hΨ K hK _ k₁ hfil hk₁) hc ?_,
    fun h₁ h₂ => (isEquivalence_iff_of_isFilteredExtension (fun K hK hfil p => hD K hK p hfil)
        hff.toInfinityCat
      hcpt (fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl) hE).2
        ⟨h₁, fun a => hjc (f.app _ a), h₂⟩⟩
  have h := hE.2.comp_right Ψ
  have h' := hjΨ.comp_left f
  rw [Category.assoc] at h
  rw [hf] at h'
  rw [← Category.assoc]
  simpa only [Category.assoc] using h.trans h'

end LanglandsTheory
