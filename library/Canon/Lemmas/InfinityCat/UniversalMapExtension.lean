import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# Recognising universal maps

A map to a left fibration with a given property is universal among such maps exactly when its
extension along another universal map is an equivalence.

## Main results

* `SSet.IsUniversalMapTo.isUniversalMapTo_iff_isEquivalenceOver`
-/

universe u

open CategoryTheory InfinityCat InfinityCat.CatTransfer

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B]

/-- Let `η : T ⟶ L` be universal among maps to left fibrations with the property `P` and let `W` be
one of these.  A map `g : T ⟶ W` is universal too exactly when its extension `c : L ⟶ W` along `η`
is an equivalence over the base. -/
theorem IsUniversalMapTo.isUniversalMapTo_iff_isEquivalenceOver {P : ObjectProperty (Over B)}
    {T L W : Over B} {η : T ⟶ L} (hη : IsUniversalMapTo P η) {g : T ⟶ W}
    (hW : leftFibrations W.hom) (hP : P W) {c : L ⟶ W}
    (hc : AreNaturallyEquivalentOver W.hom (η ≫ c).left g.left) :
    IsUniversalMapTo P g ↔ IsEquivalenceOver L.hom W.hom c.left := by
  have := hη.1.innerFibration
  have := hW.innerFibration
  have hL' := hη.1.isCoCartesianFibration
  have hW' := hW.isCoCartesianFibration
  have := quasicategory_of_innerFibration L.hom
  have := quasicategory_of_innerFibration W.hom
  constructor
  · intro hg
    obtain ⟨e, ⟨-, r, hr, her, hre⟩, he⟩ := hη.exists_isEquivalenceOver hg
    have hce : AreNaturallyEquivalentOver W.hom c.left e.left :=
      hη.areNaturallyEquivalentOver hW hP
        (areNaturallyEquivalentOver_trans hW' hc (areNaturallyEquivalentOver_symm hW' he))
    refine ⟨Over.w c, r, hr, ?_, ?_⟩
    · exact areNaturallyEquivalentOver_trans hL' her
        (areNaturallyEquivalentOver_comp_right r hr (areNaturallyEquivalentOver_symm hW' hce))
    · exact areNaturallyEquivalentOver_trans hW' (areNaturallyEquivalentOver_comp_left r hce) hre
  · intro h
    exact ⟨hW, hP, fun W' hW' hP' => IsLocalAlong.of_areNaturallyEquivalentOver hW' hc
      ((hη.2.2 W' hW' hP').comp (isLocalAlong_of_isEquivalence c h.isEquivalence hW'))⟩

end SSet

end
