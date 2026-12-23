import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Presheaves on an arbitrary simplicial set

Presheaves on a simplicial set are presheaves on any quasicategory under it by an inner anodyne
map, so they have all small colimits, and the Yoneda embedding of that quasicategory followed by
restriction stays fully faithful.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1 and Corollary 5.1.2.4.

## Main results

* `FurtherTheory.hasSmallColimits_presheaves_of_simplicialSet`
* `FurtherTheory.isFullyFaithful_yoneda_comp_restriction`
-/

universe w

open CategoryTheory MonoidalClosed Simplicial Opposite Limits SSet

namespace FurtherTheory

/-- Presheaves of spaces on any simplicial set have all small colimits. -/
theorem hasSmallColimits_presheaves_of_simplicialSet (S : SSet.{w + 1}) :
    InfinityCat.HasSmallColimits.{w} (presheaves.{w} S) := by
  let φ := MorphismProperty.factorizationData innerHornInclusions.{w + 1}.rlp.llp
    innerHornInclusions.{w + 1}.rlp (terminal.from S)
  have : InnerFibration φ.p := ⟨φ.hp⟩
  have : Quasicategory φ.Z :=
    (quasicategory_iff_of_isTerminal φ.p terminalIsTerminal).2 this
  exact (isEquivalence_restrictPresheaves_of_innerAnodyne φ.hi).hasSmallColimits_iff.1
    (InfinityCat.hasSmallColimits_presheaves φ.Z)

/-- A Yoneda embedding of a small quasicategory stays fully faithful after restriction of
presheaves along an inner anodyne map into it. -/
theorem isFullyFaithful_yoneda_comp_restriction {S C : SSet.{w + 1}} [Quasicategory C]
    (hC : ∀ n, Small.{w} (C.obj n)) {i : S ⟶ C} (hi : innerAnodyneExtensions i)
    {j : C ⟶ presheaves.{w} C} (hj : InfinityFoundations.IsYonedaEmbedding j) :
    InfinityCat.IsFullyFaithful (j ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}) := by
  have h := isEquivalence_restrictPresheaves_of_innerAnodyne hi
  have := h.1
  have := h.2.1
  exact InfinityCat.isFullyFaithful_comp_of_quasicategory
    (InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small hj) h.isFullyFaithful

end FurtherTheory
