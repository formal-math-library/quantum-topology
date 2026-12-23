import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.IndEquivalence.NerveEmbedding

/-!
# Ind-completions that are coherent nerves

An Ind-completion followed by an equivalence is one.  The Ind-completion of a full part, if it is
equivalent to a coherent nerve, is equivalent to the Ind-category of the part.

See more: J. Lurie, *Higher topos theory*, Section 5.3.5.

## Main results

* `InfinityCat.IsIndCompletion.comp_isEquivalence`
* `InfinityCat.IsIndCompletion.exists_isEquivalence_indCategory`
-/

universe w u v

open CategoryTheory MonoidalCategory Simplicial Opposite SSet SimplicialCategory SatakeTheory

namespace InfinityCat

/-- Objects that generate under small filtered colimits do so after an equivalence. -/
theorem IsEquivalence.generates_range {κ : Cardinal.{w}} {A Q N : SSet.{u}} {i : A ⟶ Q}
    {E : Q ⟶ N} (hE : IsEquivalence E)
    (hg : GeneratesUnderCardinalFilteredColimits κ (Set.range fun a : A _⦋0⦌ => i.app _ a)) :
    GeneratesUnderCardinalFilteredColimits κ
      (Set.range fun a : A _⦋0⦌ => (i ≫ E).app _ a) := by
  intro P hP hcl y
  have := hE.2.1
  obtain ⟨-, -, G, -, hG⟩ := id hE
  refine FurtherNotions.AccessibleNerve.of_vertexIso_of_closed hcl
    (nonempty_hoObj_iso_of_areNaturallyEquivalent hG y)
    (hg (fun x => P (E.app _ x)) ?_ (fun K hK p c hf hc hp => ?_) _)
  · rintro _ ⟨a, rfl⟩
    exact hP _ ⟨a, rfl⟩
  · have h := hcl K hK (p ≫ E) _ hf
      ((SSet.mapsToColimit_iff E c).1 ((hE.mapsToColimit_iff c).2 hc)) hp
    rwa [coconeApex_coconeSpaceMap] at h

section

variable {A Q : SSet.{u}} {f : A ⟶ Q}

/-- The values of a functor that exhibits an Ind-completion generate it. -/
theorem IsIndCompletion.generates_range (hf : IsIndCompletion.{w} f) :
    GeneratesUnderCardinalFilteredColimits Cardinal.aleph0.{w}
      (Set.range fun a : A _⦋0⦌ => f.app _ a) := fun P hP hcl =>
  hf.2.2.2.2.2 P (fun a => hP _ ⟨a, rfl⟩) hcl

/-- **An Ind-completion followed by an equivalence** is one. -/
theorem IsIndCompletion.comp_isEquivalence (hf : IsIndCompletion.{w} f) {D : SSet.{u}} {F : Q ⟶ D}
    (hF : IsEquivalence F) : IsIndCompletion.{w} (f ≫ F) := by
  have hg := hF.generates_range hf.generates_range
  obtain ⟨hA, _, hcol, hff, hcpt, -⟩ := hf
  obtain ⟨-, hD, G, -, hG⟩ := id hF
  refine ⟨hA, hD, fun K hK p hfil => ?_, (isFullyFaithful_comp_of_quasicategory hff.toInfinityCat
    hF.isFullyFaithful_mapSpace).toQuasicategory,
    fun a => (hF.isCardinalCompact_iff _ _).2 (hcpt a), fun P hP hcl => hg P ?_ hcl⟩
  · obtain ⟨c, hc⟩ := hcol K hK (p ≫ G) hfil
    have h := (hF.isColimitCocone_comp_iff (ι₁_coconeCylinder c)).2 (isColimitCocone_of_sset hc)
    have e := hG.comp_left p
    rw [Category.comp_id, ← Category.assoc, ← ι₀_coconeCylinder c, Category.assoc] at e
    obtain ⟨h', x', h₀, hh', -⟩ := h.exists_of_areNaturallyEquivalent e
    obtain ⟨c', hc', hx'⟩ := exists_coconeCylinder_eq (p := p) h' x' h₀ hh'.1
    exact ⟨c', IsColimitCocone.sset (by rw [hc', hx']; exact hh')⟩
  · rintro _ ⟨a, rfl⟩
    exact hP a

end

/-- **The Ind-completion of a full part is its Ind-category**, if it is equivalent to a coherent
nerve. -/
theorem IsIndCompletion.exists_isEquivalence_indCategory {C : Type (v + 1)} [Category.{v} C]
    [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)] {A Q : SSet.{v + 1}} {f : A ⟶ Q}
    (hf : IsIndCompletion.{v} f) (hi : IsFullInclusion f) {E : Q ⟶ SimplicialNerve C}
    (hE : IsEquivalence E) :
    ∃ F : Q ⟶ (indCategory A Cardinal.aleph0.{v} Cardinal.isRegular_aleph0 : SSet.{v + 1}),
      IsEquivalence F := by
  have hN := hf.comp_isEquivalence hE
  have := hf.1
  have := hf.2.1
  have := hE.2.1
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory Q.op := JoyalHorn.quasicategory_op
  have : Quasicategory (SimplicialNerve C).op := JoyalHorn.quasicategory_op
  obtain ⟨F, hF⟩ := CoherentNerve.exists_isEquivalence_indCategory (i := f ≫ E) (by
      rw [opFunctor.map_comp]
      exact isFullyFaithful_comp_of_quasicategory
        (LanglandsSpectral.isFullyFaithful_of_isFullInclusion hi.op) hE.op.isFullyFaithful_mapSpace)
    hN.generates_range (fun K hK hfil p => hN.2.2.1 K hK p hfil) hN.2.2.2.2.1
  exact ⟨E ≫ F, hE.comp hF⟩

end InfinityCat
