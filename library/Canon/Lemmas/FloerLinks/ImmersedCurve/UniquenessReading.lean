/-
Equivalence of single components of reduced collections of pulled tight curves.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Equivalence
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# Single components up to equivalence

For one component of each of two reduced collections of pulled tight curves, equivalence as
collections is regular homotopy of the curves, reversal allowed, with conjugate automorphisms.

## Main statements

* `FloerLinks.isEquivalent_singleton_iff_isIsomorphic`: the two relations agree.
-/

namespace FloerLinks

open BorderedFloer

/-- Components of reduced collections of pulled tight curves are equivalent exactly when their
curves are regularly homotopic, possibly after reversal, and their local systems isomorphic. -/
theorem isEquivalent_singleton_iff_isIsomorphic {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (hC : IsReducedCollection C) (ht : ∀ c, (C c).IsPulledTight)
    (hC' : IsReducedCollection C') (ht' : ∀ c, (C' c).IsPulledTight) (a : Fin r) (b : Fin r') :
    DecoratedCurve.IsEquivalent {C a} {C' b} ↔ (C a).IsIsomorphic (C' b) := by
  refine ⟨fun h => ?_, fun h => Relation.EqvGen.rel _ _
    ⟨0, Or.inl ⟨C a, C' b, Or.inl h, rfl, rfl⟩⟩⟩
  obtain ⟨e, he⟩ := CurveUniqueness.exists_conj_of_isEquivalent
    (CurvePosition.not_isProperPower_of_isReducedCollection hC ht a)
    (CurvePosition.not_isProperPower_of_isReducedCollection hC' ht' b) h
  refine ⟨e, he.imp (fun p => ⟨?_, p.2⟩) fun p => ⟨?_, p.2⟩⟩
  · exact CurvePosition.isRegularlyHomotopic_of_isPulledTight (ht a) (ht' b) p.1
  · let rev : DecoratedCurve := ⟨fun t => (C' b).curve (-t), (C' b).rank, (C' b).monodromy,
      (C' b).rank_pos, CurveUniqueness.isImmersedCurve_reverse (C' b).isImmersed⟩
    exact CurvePosition.isRegularlyHomotopic_of_isPulledTight (c' := rev) (ht a)
      (CurveUniqueness.isPulledTight_reverse (d := rev) (ht' b) rfl) p.1

end FloerLinks
