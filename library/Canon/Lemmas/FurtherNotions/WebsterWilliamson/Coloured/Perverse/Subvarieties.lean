import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Subvarieties
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Supports

/-!
# The degrees of a perverse complex on the variety

Let a complex on the quotient of a variety by an affine algebraic group have the degrees of a
perverse complex. Then so has the complex on the variety, where the group need not preserve the
closed subvarieties, if the sections with support in them satisfy the bound.

## Main results

* `FurtherNotions.WebsterWilliamson.hasPerverseDegrees_inverseImage_fromSpace`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- A perverse complex on the quotient of a variety is perverse on the variety, if the sections with
support in the irreducible closed subvarieties lie in the degrees of a perverse complex. -/
theorem hasPerverseDegrees_inverseImage_fromSpace {K : Plus (Charts.WeilSheaf S F R)} {e : ℤ}
    (hS : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
    (h : HasPerverseDegrees ℓ (((toSystem S F R).mapDerivedPlus.obj K)⟦e⟧))
    (h' : ∀ (U : OpenPart S.spaceStack) (d : ℕ), Adic.IsIrreducibleComplement U →
      Adic.IsComplementDim U d → ∃ V : OpenPart S.spaceStack, ¬ V.1 ≤ U.1 ∧ ∀ j < e - d,
        IsZero ((closedCohomology F R U V true j).obj
          ((inverseImage S.isSmooth_fromSpace R).mapDerivedPlus.obj K))) :
    HasPerverseDegrees ℓ ((Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus.obj
      (((toSystem S F R).mapDerivedPlus.obj K)⟦e⟧)) := by
  intro U d hU hd
  obtain ⟨V₁, hV₁, h₁⟩ := h.exists_isTorsion_restriction hS hU hd
  obtain ⟨V₂, hV₂, h₂⟩ := h' U d hU hd
  obtain ⟨V, hle₁, hle₂, hV⟩ := exists_le_of_isIrreducibleComplement hU hV₁ hV₂
  refine ⟨V, hV, fun j hj ↦ isTorsion_restriction_of_le hle₁ (h₁ j hj), fun j hj ↦
    isTorsion_restriction_of_le hle₂ ?_⟩
  let G := (Weil.inverseImage F S.isSmooth_fromSpace R).mapDerivedPlus
  let i : G.obj (((toSystem S F R).mapDerivedPlus.obj K)⟦e⟧) ≅
      (toSystem S.spaceStack F R).mapDerivedPlus.obj
        (((inverseImage S.isSmooth_fromSpace R).mapDerivedPlus.obj K)⟦e⟧) :=
    (G.commShiftIso e).app _ ≪≫ (shiftFunctor _ e).mapIso ((derivedSquare
      (inverseImageSystemIso F S.isSmooth_fromSpace R).symm).app K) ≪≫
        ((toSystem S.spaceStack F R).mapDerivedPlus.commShiftIso e).symm.app _
  obtain ⟨e₂⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V₂) true
    ((inverseImage S.isSmooth_fromSpace R).mapDerivedPlus.obj K) (rfl : e + j = _)
  exact (isTorsion_homology_closedPart_iff i).2 (.of_isZero ((h₂ (e + j) (by lia)).of_iso e₂))

end FurtherNotions.WebsterWilliamson
