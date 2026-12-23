import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseLattices

/-!
# Perverse complexes on a quotient and the conditions on the variety

A complex on the quotient of a variety is perverse if and only if the complex on the variety
satisfies the conditions of Beilinson, Bernstein and Deligne: these are about the vanishing of
sheaves with coefficients in the algebraic closure of `ℚ_[ℓ]`, on all irreducible closed
subvarieties.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasPerverseConditions`: the conditions on one subvariety.
* `FurtherNotions.WebsterWilliamson.IsBBDPerverse`: the conditions on all subvarieties.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_iff_isBBDPerverse`
-/

open CategoryTheory DerivedCategory Idempotents Limits WebsterWilliamson QuotientStack Adic

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The conditions of the perverse `t`-structure on the part in `V` of the complement of `U`, of
dimension `d`. With the inclusion `i` of this part, the cohomology sheaves of `i^* L` with
coefficients in the algebraic closure of `ℚ_[ℓ]` vanish in the degrees above `-d`, and those of
`i^! L` vanish in the degrees below `-d`. -/
def HasPerverseConditions (L : (constructibleComplex S F E).FullSubcategory) (U V : OpenPart S)
    (d : ℕ) : Prop :=
  (∀ j > -(d : ℤ), IsZero ((ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ ⋙
    toKaroubi _).obj ((closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙
      closedImage F E U ⋙ restriction F E V).obj L.obj))) ∧
  ∀ j < -(d : ℤ), IsZero ((ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ ⋙
    toKaroubi _).obj ((closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙
      closedImage F E U ⋙ restriction F E V).obj L.obj))

/-- These conditions hold on smaller parts. -/
theorem HasPerverseConditions.of_le {L : (constructibleComplex S F E).FullSubcategory}
    {U V V' : OpenPart S} {d : ℕ} (h : HasPerverseConditions L U V d) (hV : V'.1 ≤ V.1) :
    HasPerverseConditions L U V' d :=
  ⟨fun j hj ↦ ScalarExtension.isZero_iff.2 ((isTorsion_adicι_iff
      (nonempty_homology_closedRestriction_iso F E U V' j)).2 (isTorsion_restriction_of_le hV
        ((isTorsion_adicι_iff (nonempty_homology_closedRestriction_iso F E U V j)).1
          (ScalarExtension.isZero_iff.1 (h.1 j hj))))),
    fun j hj ↦ ScalarExtension.isZero_iff.2 ((isTorsion_adicι_iff
      (nonempty_homology_closedSupport_iso F E U V' j)).2 (isTorsion_restriction_of_le hV
        ((isTorsion_adicι_iff (nonempty_homology_closedSupport_iso F E U V j)).1
          (ScalarExtension.isZero_iff.1 (h.2 j hj)))))⟩

/-- The conditions of Beilinson, Bernstein and Deligne: every irreducible closed subvariety, of
dimension `d` and with the inclusion `i`, has a nonempty open part where the cohomology sheaves of
`i^* L` with coefficients in the algebraic closure of `ℚ_[ℓ]` vanish in the degrees above `-d`, and
those of `i^! L` vanish in the degrees below `-d`. -/
def IsBBDPerverse (L : (constructibleComplex S F E).FullSubcategory) : Prop :=
  ∀ (U : OpenPart S) (d : ℕ), IsIrreducibleComplement U → IsComplementDim U d →
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ HasPerverseConditions L U V d

variable {L : (constructibleComplex S F E).FullSubcategory}

/-- **A complex on the quotient of a variety is perverse if and only if the complex on the variety
is**, in the sense of Beilinson, Bernstein and Deligne. -/
theorem isPerverse_iff_isBBDPerverse :
    IsPerverse ((ofLattice S F E).obj L) ↔ IsBBDPerverse ((forgetGroup S F E).obj L) :=
  isPerverse_ofLattice_iff_isZero

end FurtherNotions.WebsterWilliamson
