import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TensorLinear

/-!
# The clauses of a compactly corepresented coefficient

When the crystals on the gerbe of square roots form a presentably symmetric monoidal
infinity-category, a functor from half-twisted crystals to complexes that is corepresented by a
compact object is linear over complexes and preserves small colimits.

See more: Gaitsgory–Rozenblyum, Chapter 1, Lemmas 7.1.5 and 9.3.6.

## Main results

* `LanglandsStatement.isVectLinear_and_preservesSmallColimits`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **A compactly corepresented coefficient is linear and preserves small colimits.** -/
theorem isVectLinear_and_preservesSmallColimits [Quasicategory (DGAlgebra k)]
    (hC : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsPresentablySymmetricMonoidal.{u})
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsCompactlyCorepresented c) : IsVectLinear c ∧ SSet.PreservesSmallColimits.{u} c := by
  have hst := isStableCategory_halfTwisted L
  have hcc := isCocomplete_halfTwisted L
  obtain ⟨o, ho, hoι⟩ := halfTwistedModule.exists_isEquivalence_underlying (L := L)
  exact ⟨isVectLinear_of_isCompactlyCorepresented hst hcc
      (halfTwistedModule.isPresentableCommutativeModule hC) ho hoι
      (exists_linear_of_isTensorWith hC ho hoι) hc,
    preservesSmallColimits_of_isCompactlyCorepresented hst hcc hc⟩

end LanglandsStatement

end
