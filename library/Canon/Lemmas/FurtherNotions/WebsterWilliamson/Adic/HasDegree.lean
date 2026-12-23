import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TorsionObjects
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.OpenStalks

/-!
# The degree of a complex on a closed substack

A complex is perverse if it lies in one degree on an open part of every irreducible closed substack,
up to torsion and in the sense of this file.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasDegree ℓ U V e L`: on the open substack `V`, the complex `L` lies
  in degree `e` along the closed complement of `U`, up to torsion.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_hasDegree`: complexes with a perverse shift.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

/-- On the open substack `V` and up to torsion, the restriction of the complex `L` to the closed
substack outside `U` lies in degrees at most `e`, and its sections with support there lie in degrees
at least `e`. -/
structure HasDegree (ℓ : ℕ) (U V : OpenPart S) (e : ℤ) (L : Plus (WeilSystem S F R)) : Prop where
  isTorsion_cokernel (j : ℤ) (hj : e < j) : IsTorsion ℓ ((Weil.restriction F V R).obj ((cokernel
    (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit).obj
      ((Plus.homologyFunctor _ j).obj L)))
  isTorsion_support (j : ℤ) (hj : j < e) : IsTorsion ℓ ((Weil.restriction F V R).obj
    ((Plus.homologyFunctor _ j).obj ((supportPart F R U).rightDerivedFunctorPlus.obj L)))

variable {ℓ : ℕ} {U V : OpenPart S} {L : Plus (WeilSystem S F R)} {e : ℤ}

theorem HasDegree.of_iso (h : HasDegree ℓ U V e L) {L' : Plus (WeilSystem S F R)} (i : L ≅ L') :
    HasDegree ℓ U V e L' where
  isTorsion_cokernel j hj := (h.isTorsion_cokernel j hj).of_iso
    ((Plus.homologyFunctor _ j ⋙ cokernel (Adjunction.ofIsRightAdjoint
      (Weil.restriction F U R)).counit ⋙ Weil.restriction F V R).mapIso i.symm)
  isTorsion_support j hj := (h.isTorsion_support j hj).of_iso
    (((supportPart F R U).rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ j ⋙
      Weil.restriction F V R).mapIso i.symm)

theorem HasDegree.mono (h : HasDegree ℓ U V e L) {V' : OpenPart S} (hV : V'.1 ≤ V.1) :
    HasDegree ℓ U V' e L where
  isTorsion_cokernel j hj := isTorsion_restriction_of_le hV (h.isTorsion_cokernel j hj)
  isTorsion_support j hj := isTorsion_restriction_of_le hV (h.isTorsion_support j hj)

/-- The degrees of a shifted complex. -/
theorem HasDegree.shift (h : HasDegree ℓ U V e L) (d : ℤ) : HasDegree ℓ U V (e - d) (L⟦d⟧) where
  isTorsion_cokernel j hj := (h.isTorsion_cokernel (d + j) (by lia)).of_iso
    ((cokernel (Adjunction.ofIsRightAdjoint (Weil.restriction F U R)).counit ⋙
      Weil.restriction F V R).mapIso ((homologyShiftIso _ d j).app L))
  isTorsion_support j hj := by
    let _ := (supportPart F R U).rightDerivedPlusCommShift
    exact (h.isTorsion_support (d + j) (by lia)).of_iso ((Weil.restriction F V R).mapIso
      ((Plus.homologyFunctor _ j).mapIso
        (((supportPart F R U).rightDerivedFunctorPlus.commShiftIso d).app L) ≪≫
          (homologyShiftIso _ d j).app _))

/-- A complex with the degrees of a perverse complex, on the closed substacks. -/
theorem HasPerverseDegrees.exists_hasDegree (h : HasPerverseDegrees ℓ L) {m : ℕ}
    (hU : Adic.IsIrreducibleComplement U) (hm : Adic.IsComplementDim U m) :
    ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ HasDegree ℓ U V (-m) L := by
  obtain ⟨V, hV, h₁, h₂⟩ := h U m hU hm
  refine ⟨V, hV, fun j hj ↦ (h₁ j hj).of_iso ((Weil.restriction F V R).mapIso ?_),
    fun j hj ↦ (h₂ j hj).of_iso ((Weil.restriction F V R).mapIso ?_)⟩
  · exact (nonempty_homology_closedPart_iso U L j).some.symm ≪≫
      ((Weil.closedImage F R U).mapDerivedPlusHomologyIso j).app _
  · exact (Plus.homologyFunctor _ j).mapIso
      ((nonempty_rightAdjoint_rightDerived_iso
        (.ofIsLeftAdjoint (Weil.restriction F U R))).some.symm.app L) ≪≫
          ((Weil.closedImage F R U).mapDerivedPlusHomologyIso j).app _

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A complex with a perverse shift is a direct summand of a lattice that lies in one degree on an
open part of every irreducible closed substack. -/
theorem exists_hasDegree {X : Weil.RationalComplex S F E} {d : ℤ}
    (h : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧)) :
    ∃ L : (Weil.latticeComplex S F E).FullSubcategory,
      Nonempty (Retract X ((Weil.ofLattice S F E).obj L)) ∧ ∀ (U : OpenPart S) (m : ℕ),
        Adic.IsIrreducibleComplement U → Adic.IsComplementDim U m →
          ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧ HasDegree ℓ U V (d - m) L.obj := by
  obtain ⟨_, ⟨L, hL, ⟨i⟩⟩, ⟨s⟩⟩ := h
  refine ⟨L⟦-d⟧, ⟨(Retract.ofIso (shiftShiftNeg X d).symm).trans
    ((s.map (shiftFunctor _ (-d))).trans (.ofIso ((shiftFunctor _ (-d)).mapIso i.symm ≪≫
      ((Weil.ofLattice S F E).commShiftIso (-d)).symm.app L)))⟩, fun U m hU hm ↦ ?_⟩
  obtain ⟨V, hV, h⟩ := hL.exists_hasDegree hU hm
  have h₁ := (h.shift (-d)).of_iso
    (((Weil.latticeComplex S F E).ι.commShiftIso (-d)).symm.app L)
  exact ⟨V, hV, by rwa [show d - m = -m - -d by lia]⟩

end FurtherNotions.WebsterWilliamson
