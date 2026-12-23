import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowSummand
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable

/-!
# Universal arrows to pullbacks of half-twisted crystals

Where an object has a universal arrow to the pullback of crystals along a map to the gerbe of
square roots, the half-twisted summand of its target carries one to the pullback of half-twisted
crystals, and is compact there if that target is compact.

## Main results

* `LanglandsStatement.exists_isUniversalArrow_halfTwisted`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- **The half-twisted left adjoint of a pullback at one object**: from a universal arrow to the
pullback of crystals, one to the pullback of half-twisted crystals. -/
theorem exists_isUniversalArrow_halfTwisted {Z : Prestack k}
    (f : Z ⟶ (squareRootGerbe L).deRham) {y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {B : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {e : Edge y ((Prestack.underlyingPullback f).app _ B)}
    (he : IsUniversalArrow (Prestack.underlyingPullback f) e) :
    ∃ (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
      (η : Edge y (((halfTwisted L).ι ≫ Prestack.underlyingPullback f).app _ A)),
      IsUniversalArrow ((halfTwisted L).ι ≫ Prestack.underlyingPullback f) η ∧
        (SSet.IsCardinalCompact.{u} Cardinal.aleph0 B →
          SSet.IsCardinalCompact.{u} Cardinal.aleph0 A) := by
  have hY := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham
  have hZ := Prestack.isStableCategory_qcoh Z
  have := hY.quasicategory
  have := hZ.quasicategory
  obtain ⟨G, r, hG, hr⟩ := exists_halfTwisted_summand L B
  obtain ⟨η, hη⟩ := exists_isUniversalArrow_fullSubcomplex_ι_comp.{u} hY hZ
    (Prestack.preservesSmallColimits_underlyingPullback_field f) (isStableCategory_halfTwisted L)
    (preservesSmallColimits_halfTwisted_ι L) he ⟨G, hG⟩ r
    fun x hx g => (hr x ((vertex_mem_fullSubcomplex_iff _).2 hx)).2 g
  exact ⟨⟨G, hG⟩, η, hη, fun hB =>
    (isClosedUnderSmallColimits_halfTwisted L).isCardinalCompact
      (Prestack.isCocomplete_qcoh (squareRootGerbe L).deRham) ⟨G, hG⟩
      (isCardinalCompact_of_retract r hB)⟩

end LanglandsStatement

end
