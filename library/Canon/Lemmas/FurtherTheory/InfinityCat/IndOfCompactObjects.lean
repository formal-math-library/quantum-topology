import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators

/-!
# Compact generation and Ind-completions

A compactly generated infinity-category is the Ind-completion of its full subcategory of compact
objects.  Conversely a cocomplete, locally small infinity-category that is the Ind-completion of an
essentially small full subcategory is compactly generated.

See more: Lurie, *Higher topos theory*, Section 5.5.7.

## Main results

* `InfinityCat.IsCompactlyGenerated.isIndCompletion`,
  `InfinityCat.isCompactlyGenerated_of_isIndCompletion`: the two statements.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory
open scoped Cardinal

namespace InfinityCat

variable {C : SSet.{u}}

/-- **A compactly generated infinity-category is the Ind-completion of its compact objects.** -/
theorem IsCompactlyGenerated.isIndCompletion (hC : IsCompactlyGenerated.{w} C) {P : Set (C _⦋0⦌)}
    (hP : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ x ↔ x ∈ P) :
    IsIndCompletion.{w} (fullSubcomplex C P).ι := by
  have := hC.1
  obtain ⟨-, hco, -, S, -, hS, hgen⟩ := hC
  have hq : Quasicategory (fullSubcomplex C P : SSet.{u}) := inferInstance
  refine ⟨hq, ‹_›, fun K hK p _ => hco K hK p, (isFullyFaithful_fullSubcomplex_ι P).toQuasicategory,
    fun a => (hP _).2 ((vertex_mem_fullSubcomplex_iff _).1 a.2), fun Q hQ hcl x => ?_⟩
  obtain ⟨K, hK, p, c, hfil, hk, hc, rfl⟩ := hgen x
  exact hcl K hK p c hfil hc fun k =>
    hQ ⟨_, (vertex_mem_fullSubcomplex_iff _).2 ((hP _).1 (hS _ (hk k)))⟩

/-- **The Ind-completion of an essentially small full subcategory is compactly generated**, if it is
cocomplete and locally small. -/
theorem isCompactlyGenerated_of_isIndCompletion {P S : Set (C _⦋0⦌)}
    (hP : IsIndCompletion.{w} (fullSubcomplex C P).ι) (hco : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    [Small.{w} S] (hSP : S ⊆ P) (hS : ∀ x ∈ P, ∃ s ∈ S, ∃ e : Edge s x, IsInvertibleEdge e) :
    IsCompactlyGenerated.{w} C := by
  obtain ⟨_, _, hfil, -, hc, hgen⟩ := hP
  have hc' : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s := fun s hs =>
    hc ⟨s, (vertex_mem_fullSubcomplex_iff _).2 (hSP hs)⟩
  have hdet : DetectsInvertible S :=
    DetectsInvertible.of_closure (fun _ => True) fun Q hSQ hQ x => by
      refine hgen (· ∈ Q) (fun a => ?_) (fun K _ p c _ hcol hk => ?_) x
      · obtain ⟨s, hs, e, he⟩ := hS _ ((vertex_mem_fullSubcomplex_iff _).1 a.2)
        obtain ⟨h, h₀, hh⟩ :=
          (isColimitCocone_const_stdSimplex_zero s).exists_of_invertible_edge e he
        refine hQ _ trivial h _ hh fun k => ?_
        rw [h₀, comp_const, const_app_zero]
        exact hSQ hs
      · refine hQ K trivial (coconeCylinder c) _ (isColimitCocone_of_sset hcol) fun k => ?_
        rw [ι₀_coconeCylinder]
        exact hk k
  obtain ⟨G, hGsmall, -, hG, -, hgen'⟩ :=
    exists_filteredGenerators hco hloc Cardinal.isRegular_aleph0 S hc' hdet
  refine ⟨‹_›, hco, hloc, G, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hKf, hh, hk⟩ := hgen' x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hKf, hk, hh.sset, ha⟩

end InfinityCat
