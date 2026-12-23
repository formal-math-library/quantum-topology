import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FiltrationUniqueness
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseFiltrations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.VarietyDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Filtration
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.HalfTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedMember
import Canon.Lemmas.Supplements.WebsterWilliamson.PerverseExtensions

/-!
# Weight filtrations of perverse sheaves

Let a constructible `ℓ`-adic complex have a filtration whose graded pieces are perverse after a
common shift. Then the complex is perverse after this shift, and so are the half twists of the
complex and of the pieces.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasQuotientDegrees W`: the complex and the graded pieces of `W` have
  the degrees of shifted perverse complexes on the quotient itself.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_halfTwist`: half twists of perverse complexes.
* `FurtherNotions.WebsterWilliamson.isPerverse_of_isGradedComplex`: the weight filtrations.
-/

open CategoryTheory Functor DerivedCategory Limits Pretriangulated Triangulated WebsterWilliamson
open WebsterWilliamson.SpectralObject StatementNotions.WebsterWilliamson QuotientStack ZeroObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The cohomology sheaves of the restriction of a half twist to a closed substack. -/
theorem nonempty_restrictionSheaf_sheafTwist_iso (U V : OpenPart S) (r : SquareRoot E k)
    (d j : ℤ) :
    Nonempty ((Adic.sheafTwist S F r d).mapDerivedPlus ⋙ Adic.closedRestriction F E U ⋙
        Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙ Adic.restriction F E V ≅
      (Adic.closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
        Adic.restriction F E V) ⋙ Adic.sheafTwist (Weil.openSubstack V) F r d) := by
  let α (U : OpenPart S) := (sheafTwistRestrictionIso (F := F) U r d).symm
  have : (kernelMap (α U)).Additive := { }
  let c : Adic.closedImage F E U ⋙ Adic.sheafTwist S F r d ≅
      kernelMap (α U) ⋙ Adic.closedImage F E U := Iso.refl _
  exact ⟨(compSquare (derivedLeftAdjointSquare c) (compSquare
    ((kernelMap (α U)).mapDerivedPlusHomologyIso j).symm (compSquare c (α V)))).symm⟩

/-- A half twist has the degrees of a perverse complex, if the complex has. -/
theorem hasPerverseDegrees_sheafTwist {X : Plus (Adic.ModuleSystem S F E)}
    (h : HasPerverseDegrees ℓ ((adicι S F E).mapDerivedPlus.obj X)) (r : SquareRoot E k) (d : ℤ) :
    HasPerverseDegrees ℓ
      ((adicι S F E).mapDerivedPlus.obj ((Adic.sheafTwist S F r d).mapDerivedPlus.obj X)) := by
  refine hasPerverseDegrees_adicι_iff.2 fun U m hU hm ↦ ?_
  obtain ⟨V, hV, h₁, h₂⟩ := hasPerverseDegrees_adicι_iff.1 h U m hU hm
  exact ⟨V, hV, fun j hj ↦ ((h₁ j hj).map (Adic.sheafTwist _ F r d)).of_iso
      ((nonempty_restrictionSheaf_sheafTwist_iso U V r d j).some.app X),
    fun j hj ↦ ((h₂ j hj).map (Adic.sheafTwist _ F r d)).of_iso
      ((nonempty_supportSheaf_sheafTwist_iso U V r d j).some.app X)⟩

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- A half twist of a perverse complex is perverse. -/
theorem isPerverse_halfTwist {K : Adic.RationalComplex S F E} (h : Adic.IsPerverse K)
    (r : SquareRoot E k) (d : ℤ) : Adic.IsPerverse ((Adic.halfTwist S F r d).obj K) := by
  rw [isPerverse_eq] at h ⊢
  obtain ⟨X, hX, ⟨t⟩⟩ := Adic.hasLattice_iff.1 h
  refine Adic.hasLattice_iff.2 ⟨(Adic.latticeTwist S F r d).obj X, ?_,
    ⟨(t.map _).trans (.ofIso ((Adic.ofLatticeTwistIso S F r d).app X))⟩⟩
  exact hasPerverseDegrees_forgetGroup_iff.1 ((HasPerverseDegrees ℓ).prop_of_iso
    ((ObjectProperty.ι _ ⋙ (adicι _ F E).mapDerivedPlus).mapIso
      ((latticeTwistMapIso S.isSmooth_fromSpace F r d).symm.app X))
        (hasPerverseDegrees_sheafTwist (hasPerverseDegrees_forgetGroup_iff.2 hX) r d))

variable {r : SquareRoot E k} {d : ℤ}

/-- The degrees of a complex on the variety decide whether a shift of a half twist is perverse. -/
theorem isPerverse_shift_twistShift {X : (Adic.constructibleComplex S F E).FullSubcategory}
    {e n : ℤ} (h : HasPerverseDegrees ℓ ((Weil.inverseImage F S.isSmooth_fromSpace
      _).mapDerivedPlus.obj (((adicι S F E).mapDerivedPlus.obj X.obj)⟦e⟧))) (he : d + n = e) :
    Adic.IsPerverse (((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj X))⟦n⟧) := by
  have i : ((adicι S F E).mapDerivedPlus.obj X.obj)⟦e⟧ ≅
      (adicι S F E).mapDerivedPlus.obj (X⟦e⟧).obj :=
    ((adicι S F E).mapDerivedPlus.commShiftIso e).symm.app _ ≪≫ (adicι S F E).mapDerivedPlus.mapIso
      (((Adic.constructibleComplex S F E).ι.commShiftIso e).symm.app X)
  have j : (Adic.halfTwist S F r d).obj ((Adic.ofLattice S F E).obj (X⟦e⟧)) ≅
      ((Adic.halfTwist S F r d).obj ((Adic.ofLattice S F E).obj X))⟦e⟧ :=
    (Adic.ofLatticeTwistIso S F r d).app _ ≪≫
      (Adic.ofLattice S F E).mapIso (((Adic.latticeTwist S F r d).commShiftIso e).app X) ≪≫
        ((Adic.ofLattice S F E).commShiftIso e).app _ ≪≫
          (shiftFunctor _ e).mapIso ((Adic.ofLatticeTwistIso S F r d).symm.app X)
  exact ObjectProperty.prop_of_iso _ (j ≪≫ (shiftFunctorAdd' _ d n e he).app _)
    (isPerverse_halfTwist (isPerverse_ofLattice ((HasPerverseDegrees ℓ).prop_of_iso
      (Functor.mapIso _ i) h)) r d)

section

variable {A : (Adic.constructibleComplex S F E).FullSubcategory}
  {N : CochainComplex (Adic.constructibleComplex S F E).FullSubcategory ℤ}

/-- The weight filtration is that of a shifted perverse sheaf, if the graded pieces are perverse. -/
theorem isPerverse_of_isGradedComplex (h : IsGradedComplex A N)
    (W : Adic.PureFiltration ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj A)))
    (i : gradedComplex W.toSpectralObject antitone_coe_neg ≅
      ((Adic.ofLattice S F E).mapHomologicalComplex _).obj
        (((latticeTwistShift r d).mapHomologicalComplex _).obj N)) {e : ℤ}
    (hN : ∀ p, HasPerverseDegrees ℓ ((Weil.inverseImage F S.isSmooth_fromSpace
      _).mapDerivedPlus.obj (((adicι S F E).mapDerivedPlus.obj (N.X p).obj)⟦e - p⟧))) :
    W.IsPerverse := by
  let P := (HasPerverseDegrees ℓ).inverseImage
    (Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E)).mapDerivedPlus
  refine (isPerverse_iff_forall_graded W).2 ⟨e - d,
    isPerverse_shift_twistShift (((h.map ((Adic.constructibleComplex S F E).ι ⋙
      (adicι S F E).mapDerivedPlus)).shift e).prop (P := P) fun p ↦ ?_) (add_sub_cancel _ _),
        fun v ↦ ?_⟩
  · exact P.prop_of_iso ((shiftFunctorAdd' _ e (-p) (e - p) rfl).app _) (hN p)
  · obtain ⟨j⟩ := nonempty_graded_iso_shift i v
    exact ObjectProperty.prop_of_iso _ ((shiftFunctorAdd' _ v (e - d) (v + (e - d)) rfl).app _ ≪≫
      (shiftFunctor _ (e - d)).mapIso (j ≪≫ (shiftFunctor _ v).mapIso
        ((ofLatticeTwistShiftIso r d).app (N.X (-v)))).symm)
          (isPerverse_shift_twistShift (hN (-v)) (by lia))

end

variable {K : Adic.RationalComplex S F E} {W : Adic.PureFiltration K}

variable (W) in
/-- The complex and the graded pieces of the weight filtration have, after a common shift, lattices
with the degrees of a perverse complex on the closed substacks of the quotient. -/
def HasQuotientDegrees : Prop :=
  IsFiltration (Adic.HasLattice ((HasPerverseDegrees ℓ).inverseImage (adicι S F E).mapDerivedPlus))
    Adic.IsPure K W.toSpectralObject

/-- The weight filtration of a shifted perverse sheaf has these degrees. -/
theorem hasQuotientDegrees_of_isPerverse (h : W.IsPerverse) : HasQuotientDegrees W := by
  have key : Adic.IsPerverse ≤
      Adic.HasLattice ((HasPerverseDegrees ℓ).inverseImage (adicι S F E).mapDerivedPlus) := by
    rw [isPerverse_eq]
    exact ObjectProperty.monotone_retractClosure (ObjectProperty.map_monotone
      (fun _ ↦ hasPerverseDegrees_of_inverseImage) _)
  exact ⟨⟨W.iso⟩, W.finite, ((isPerverse_iff_forall_graded W).1 h).imp fun _ h ↦
    ⟨key _ h.1, fun i ↦ key _ (h.2 i)⟩, W.isPure⟩

end FurtherNotions.WebsterWilliamson
