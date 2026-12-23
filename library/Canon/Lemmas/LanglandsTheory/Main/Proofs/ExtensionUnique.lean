import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Uniqueness

/-!
# Functors out of an Ind-completion are determined by the generators

Restriction along an Ind-completion of an essentially small infinity-category is an equivalence
from the functors that preserve filtered colimits, so two of these with naturally equivalent
restrictions are naturally equivalent.  So an extension of a functor along one Ind-completion is
carried to its extension along any other by the equivalence of the two.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_of_restriction`
* `LanglandsTheory.exists_isEquivalence_comp_extension`
-/

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet InfinityCat

namespace LanglandsTheory

variable {C A E J : SSet.{w + 1}} [∀ n, Small.{w} (J.obj n)] {φ : J ⟶ C}

/-- Two functors that preserve filtered colimits on an Ind-completion of an essentially small
infinity-category and agree on the generators are naturally equivalent. -/
theorem areNaturallyEquivalent_of_restriction (hφ : InfinityCat.IsEquivalence φ) {j : C ⟶ A}
    (hj : IsIndCompletion.{w} j) [Quasicategory E] (hE : HasFilteredColimits.{w} E) {F G : A ⟶ E}
    (hF : InfinityCat.PreservesFilteredColimits.{w} F) (hG : InfinityCat.PreservesFilteredColimits.{w} G)
    (h : AreNaturallyEquivalent (j ≫ F) (j ≫ G)) : AreNaturallyEquivalent F G := by
  have : Quasicategory J := hφ.1
  have : Quasicategory A := hj.snd.fst
  obtain ⟨hV, -, T, hT, -⟩ := (hj.equivalence_comp hφ).isEquivalence_restriction hE
  have := hV
  let V : SSet.{w + 1} := (filteredColimitFunctors.{w} A E : SSet.{w + 1})
  let R := (filteredColimitFunctors.{w} A E).ι ≫ (pre (φ ≫ j)).app E
  have hmem : ∀ {H : A ⟶ E}, InfinityCat.PreservesFilteredColimits.{w} H →
      homVertexEquiv A E H ∈ (filteredColimitFunctors.{w} A E).obj (op ⦋0⦌) := fun {H} hH =>
    (vertex_mem_fullSubcomplex_iff _).2 <| show InfinityCat.PreservesFilteredColimits.{w}
      (homOfVertex (homVertexEquiv A E H)) from
        ((homVertexEquiv A E).symm_apply_apply H).symm ▸ hH
  have hval : ∀ {H : A ⟶ E} (hH : InfinityCat.PreservesFilteredColimits.{w} H),
      R.app _ (⟨_, hmem hH⟩ : V _⦋0⦌) = homVertexEquiv J E (φ ≫ j ≫ H) := fun {H} hH => by
    apply (homVertexEquiv J E).symm.injective
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    exact (RightCompleteness.homOfVertex_pre (φ ≫ j) _).trans
      (congrArg ((φ ≫ j) ≫ ·) ((homVertexEquiv A E).symm_apply_apply H))
  have hR : VertexIso ((ihom J).obj E) (R.app _ (⟨_, hmem hF⟩ : V _⦋0⦌))
      (R.app _ (⟨_, hmem hG⟩ : V _⦋0⦌)) := by
    rw [hval hF, hval hG]
    exact areNaturallyEquivalent_iff_vertexIso.1 (h.comp_left φ)
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hT (⟨_, hmem hF⟩ : V _⦋0⦌)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hT (⟨_, hmem hG⟩ : V _⦋0⦌)
  obtain ⟨c⟩ := Nonempty.map (Functor.mapIso (hoFunctor.map T).toFunctor) hR
  have : VertexIso V ⟨_, hmem hF⟩ ⟨_, hmem hG⟩ := ⟨a ≪≫ c ≪≫ b.symm⟩
  exact areNaturallyEquivalent_iff_vertexIso.2
    (Nonempty.map (Functor.mapIso (hoFunctor.map (filteredColimitFunctors.{w} A E).ι).toFunctor) this)

/-- An equivalence of two Ind-completions carries one extension of a functor to the other. -/
theorem exists_isEquivalence_comp_extension (hφ : InfinityCat.IsEquivalence φ) {A' : SSet.{w + 1}}
    {j : C ⟶ A} (hj : IsIndCompletion.{w} j) {j' : C ⟶ A'} (hj' : IsIndCompletion.{w} j')
    [Quasicategory E] (hE : HasFilteredColimits.{w} E) {F : A ⟶ E} {F' : A' ⟶ E}
    (hF : InfinityCat.PreservesFilteredColimits.{w} F) (hF' : InfinityCat.PreservesFilteredColimits.{w} F')
    (h : AreNaturallyEquivalent (j ≫ F) (j' ≫ F')) :
    ∃ U : A ⟶ A', InfinityCat.IsEquivalence U ∧ AreNaturallyEquivalent F (U ≫ F') := by
  have : Quasicategory C := hj.fst
  have : Quasicategory A := hj.snd.fst
  have : Quasicategory A' := hj'.snd.fst
  obtain ⟨U, hU, hUj⟩ := hj.exists_isEquivalence hφ hj'
  refine ⟨U, hU, areNaturallyEquivalent_of_restriction hφ hj hE hF
    (fun K hK p c hfil hc => ?_) (h.trans ?_)⟩
  · exact (hU.preservesSmallColimits K hK p c hc).comp fun c₁ hc₁ => hF' K hK _ c₁ hfil hc₁
  · have h' := (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hUj).comp_right F'
    rw [Category.assoc] at h'
    exact h'.symm

end LanglandsTheory
