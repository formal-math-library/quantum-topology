import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallFillers
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableTarget
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.JointPreservation
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.FibrewiseInd

/-!
# Functors out of Ind-completions of essentially small stable infinity-categories

Restriction to a stable infinity-category that is equivalent to a small one is an equivalence from
the colimit-preserving functors on its Ind-completion to the right exact functors.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10, 5.5.1.9 and 5.5.8.6.

## Main results

* `FurtherTheorems.SmallTensor.isEquivalenceBetween_restrict`: smaller parts.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_of_eachVariable`
* `FurtherTheorems.SmallTensor.isEquivalenceBetween_pre_rightExact`
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.SmallTensor

open FunctorFamilies

attribute [local instance] InfinityCat.quasicategory_tensorObj

/-- An equivalence between parts restricts to smaller parts. -/
theorem isEquivalenceBetween_restrict {X Y : SSet.{w + 1}} {F : X ⟶ Y} {S S' : Set (X _⦋0⦌)}
    {T T' : Set (Y _⦋0⦌)} (h : IsEquivalenceBetween F S T) (hS : ∀ x ∈ S', x ∈ S)
    (hT : ∀ y ∈ T', y ∈ T) (hST : ∀ x ∈ S, (x ∈ S' ↔ F.app _ x ∈ T'))
    (hT' : ∀ a b, Y.VertexIso a b → a ∈ T' → b ∈ T') : IsEquivalenceBetween F S' T' := by
  obtain ⟨G, hG, e⟩ := h
  have hGx : ∀ x : (InfinityCat.fullSubcomplex X S : SSet.{w + 1}) _⦋0⦌,
      (G.app _ x).1 = F.app _ x.1 := fun x => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) x
    exact e
  obtain ⟨G', hG', e'⟩ := exists_isEquivalence_restrict_of_iff e (P := {x | x.1 ∈ S'})
    (Q := {y | y.1 ∈ T'})
    (fun x => (hST x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)).trans
      (iff_of_eq (congrArg (· ∈ T') (hGx x).symm)))
    fun a b hab ha => hT' _ _ (nonempty_hoIso_map (InfinityCat.fullSubcomplex Y T).ι hab) ha
  obtain ⟨Φ, hΦ⟩ := exists_iso_fullSubcomplex_subtype hS
  obtain ⟨Ψ, hΨ⟩ := exists_iso_fullSubcomplex_subtype hT
  refine ⟨Φ.hom ≫ G' ≫ Ψ.inv, ?_, ?_⟩
  · rw [← hΨ, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hG', hG,
      reassoc_of% hΦ]
  · have := e'.1
    have := e'.2.1
    have := quasicategory_of_iso Φ.symm
    have := quasicategory_of_iso Ψ.symm
    exact (isEquivalence_of_isIso Φ.hom).comp (e'.comp (isEquivalence_of_isIso Ψ.inv))

/-- A functor that preserves small colimits in each variable preserves filtered colimits. -/
theorem preservesFilteredColimits_of_eachVariable {X Y E : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory E] (hX : HasFilteredColimits.{w} X)
    (hY : HasFilteredColimits.{w} Y) (hE : HasFilteredColimits.{w} E) {H : X ⊗ Y ⟶ E}
    (hH : PreservesColimitsInEachVariable.{w} H) : InfinityCat.PreservesFilteredColimits.{w} H := by
  refine preservesFilteredColimits_of_isColimitCocone_comp fun K hK hfil h x hh => ?_
  have hs := isSifted_of_isCardinalFiltered Cardinal.isRegular_aleph0 hfil
  exact (FoundationalLemmas.preservesColimitsOfShape_tensor_iff_of_isSifted hs
    (hX.hasColimitsOfShape hK hfil) (hY.hasColimitsOfShape hK hfil)
    (hE.hasColimitsOfShape hK hfil) H).2 ⟨fun y => (preservesSmallColimits_iff _).1 (hH.1 y) K hK,
      fun x => (preservesSmallColimits_iff _).1 (hH.2 x) K hK⟩ h x hh

variable {C D E C₀ : SSet.{w + 1}}

/-- **Colimit-preserving functors out of an Ind-completion**, for an essentially small source. -/
theorem isEquivalenceBetween_pre_rightExact [Quasicategory E] {j : C ⟶ D}
    (hj : IsIndCompletion.{w} j) (hC₀ : ∀ n, Small.{w} (C₀.obj n)) {e : C₀ ⟶ C}
    (he : IsEquivalence e) (hC : IsStableCategory C) (hE : InfinityCat.IsPresentable.{w} E) :
    IsEquivalenceBetween ((pre j).app E) (cocontinuousMaps.{w} D E)
      {G | SSet.IsRightExact (homOfVertex G)} := by
  have := hj.choose
  have := hj.choose_spec.choose
  have := he.1
  obtain ⟨-, -, G, h₁, h₂⟩ := id he
  have hC₀' := hasFiniteColimits_of_stable (isStableCategory_of_isEquivalence (F := G)
    ⟨‹_›, ‹_›, e, h₂.symm, h₁.symm⟩ hC)
  have hjr := (hj.hasColimitsOfShape_isRightExact he hC).2
  have h : IsEquivalenceBetween ((pre (e ≫ j)).app E) (cocontinuousMaps.{w} D E)
      {G | SSet.IsRightExact (homOfVertex G)} :=
    (hj.equivalence_comp he).exists_isEquivalence_rightExact hC₀'
      (isRightExact_comp he.isRightExact hjr) (hj.hasSmallFillers he) hE
  have h' : IsEquivalenceBetween ((pre e).app E) {G | SSet.IsRightExact (homOfVertex G)}
      {G | SSet.IsRightExact (homOfVertex G)} :=
    ⟨_, rightExactPrecomp_ι e he.isRightExact, isEquivalence_rightExactPrecomp he⟩
  refine SatakeTheory.isEquivalenceBetween_of_square (Φ := 𝟙 _) ?_
    (SatakeTheory.isEquivalenceBetween_preimage_of_isIso (𝟙 _) fun _ => Iff.rfl) h' h fun F hF => ?_
  · rw [Category.id_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  · change SSet.IsRightExact _
    rw [homOfVertex_pre_app_vertex]
    exact isRightExact_comp hjr fun K _ p c hc => hF K (fun _ => inferInstance) p c hc

end FurtherTheorems.SmallTensor
