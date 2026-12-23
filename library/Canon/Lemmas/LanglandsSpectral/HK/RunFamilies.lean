import Canon.Lemmas.LanglandsSpectral.HK.RunLattices

/-!
# Elements of the relative determinant of a run as families of one rank

## Main definitions

* `LanglandsSpectral.runFamily`: the maps of an element at the stages of one rank, linearly.

## Main results

* `LanglandsSpectral.bijective_runFamily`: for a reductive group these are the compatible families.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.ChainPoint

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The maps of an element of the relative determinant of a run at the stages of one rank. -/
def runFamily [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    A.RunDet D →ₗ[A.algebra] RankedDet.Family A.algebra (A.graphsSumIdeal D.labels)
      (A.agreeing D.agreesOff_before_after) where
  toFun := RunDet.family
  map_add' ω ω' := RelativeDet.ranked_add _ ω.1 ω'.1
  map_smul' c ω := RelativeDet.ranked_smul _ c ω.1

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)

/-- Every compatible family comes from exactly one element of the relative determinant. -/
theorem bijective_runFamily :
    Function.Bijective ((runFamily A D).codRestrict (rankedDetLine A.algebra
      (A.graphsSumIdeal D.labels) (A.agreeing D.agreesOff_before_after))
        (isCompatible_family hH A)) :=
  ⟨fun _ _ e => eq_of_rankedFamily_eq hH A D.agreesOff_before_after (congrArg Subtype.val e),
    fun ζ => (exists_rankedFamily_eq hH A D.agreesOff_before_after ζ.2).imp fun _ => Subtype.ext⟩

include hH in
/-- **The relative determinant of a run is the line of compatible families** at the stages of one
rank. -/
theorem exists_runFamilyEquiv : ∃ e : A.RunDet D ≃ₗ[A.algebra] rankedDetLine A.algebra
    (A.graphsSumIdeal D.labels) (A.agreeing D.agreesOff_before_after), ∀ ω,
      (e ω).1 = RunDet.family ω :=
  ⟨.ofBijective _ (bijective_runFamily hH A D), fun _ => rfl⟩

end LanglandsSpectral

end
