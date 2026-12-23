import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothStacks

/-!
# Perverse complexes of `ℓ`-adic systems and sheaves on charts

The conditions on a perverse complex and on a pure complex of `ℓ`-adic systems may be checked for
the complex of Weil systems.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_eq`, `FurtherNotions.WebsterWilliamson.isPerverse_ofLattice`
* `FurtherNotions.WebsterWilliamson.isPure_ofLattice`
-/

open CategoryTheory Functor DerivedCategory Limits Pretriangulated WebsterWilliamson Charts
open QuotientStack braidStack StatementNotions.WebsterWilliamson ZeroObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A composition of additive functors preserves zero objects. -/
theorem isZero_comp_comp_comp {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Preadditive E] {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D} {K : D ⥤ E} [F.Additive] [G.Additive]
    [H.Additive] [K.Additive] {X : A} (hX : IsZero X) : IsZero ((F ⋙ G ⋙ H ⋙ K).obj X) :=
  K.map_isZero (H.map_isZero (G.map_isZero (F.map_isZero hX)))

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

instance : (HasPerverseDegrees ℓ (S := S) (F := F) (R := R)).IsClosedUnderIsomorphisms where
  of_iso e h U d hU hd := (h U d hU hd).imp fun _ hV ↦
    ⟨hV.1, fun j hj ↦ (hV.2.1 j hj).of_iso (Functor.mapIso _ e.symm),
      fun j hj ↦ (hV.2.2 j hj).of_iso (Functor.mapIso _ e.symm)⟩

instance : (HasPerverseDegrees ℓ (S := S) (F := F) (R := R)).ContainsZero where
  exists_zero := by
    obtain ⟨V, hV⟩ := exists_openPart_eq_top S
    have h (U : OpenPart S) (b : Bool) : (Weil.closedPart F R U b).Additive := by
      cases b <;> exact inferInstanceAs (rightDerivedFunctorPlus _).Additive
    exact ⟨0, isZero_zero _, fun U m hU hm ↦ ⟨V, fun h ↦ hU.1 (top_le_iff.1 (hV ▸ h)),
      fun j _ ↦ .of_isZero (isZero_comp_comp_comp (isZero_zero _)),
      fun j _ ↦ .of_isZero (isZero_comp_comp_comp (isZero_zero _))⟩⟩

attribute [local instance] rightDerivedPlusCommShift isTriangulated_rightDerivedFunctorPlus in
/-- The cohomology of the second complex of a distinguished triangle on an open part of a closed
substack is torsion, if that of the others is. -/
theorem isTorsion_closedPart_of_distTriang {U V V' W : OpenPart S} (hV : W.1 ≤ V.1)
    (hV' : W.1 ≤ V'.1) (b : Bool) (j : ℤ) {T : Triangle (Plus (WeilSystem S F R))}
    (hT : T ∈ distTriang _)
    (h₁ : IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙
      Weil.closedImage F R U ⋙ Weil.restriction F V R).obj T.obj₁))
    (h₃ : IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙
      Weil.closedImage F R U ⋙ Weil.restriction F V' R).obj T.obj₃)) :
    IsTorsion ℓ ((Weil.closedPart F R U b ⋙ Plus.homologyFunctor _ j ⋙ Weil.closedImage F R U ⋙
      Weil.restriction F W R).obj T.obj₂) := by
  have key (G : Plus (WeilSystem S F R) ⥤ Plus (Weil.ClosedSystem F R U)) [G.CommShift ℤ]
      [G.IsTriangulated] := ((Plus.homologyFunctor _ j).map_distinguished_exact _
        (G.map_distinguished _ hT)).map (Weil.closedImage F R U ⋙ Weil.restriction F W R)
  cases b <;> exact .of_exact (key (rightDerivedFunctorPlus _))
    (isTorsion_restriction_of_le hV h₁) (isTorsion_restriction_of_le hV' h₃)

instance : (HasPerverseDegrees ℓ (S := S) (F := F) (R := R)).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ U m hU hm ↦ by
    obtain ⟨V₁, hV₁, h₁, h₁'⟩ := h₁ U m hU hm
    obtain ⟨V₃, hV₃, h₃, h₃'⟩ := h₃ U m hU hm
    obtain ⟨V, hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU hV₁ hV₃
    exact ⟨V, hVU, fun j hj ↦ isTorsion_closedPart_of_distTriang hV hV' _ j hT (h₁ j hj) (h₃ j hj),
      fun j hj ↦ isTorsion_closedPart_of_distTriang hV hV' _ j hT (h₁' j hj) (h₃' j hj)⟩

end

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The degrees of a perverse complex, for `ℓ`-adic systems. -/
theorem hasPerverseDegrees_adicι_iff {L : Plus (Adic.ModuleSystem S F E)} :
    HasPerverseDegrees ℓ ((adicι S F E).mapDerivedPlus.obj L) ↔ ∀ (U : OpenPart S) (d : ℕ),
      Adic.IsIrreducibleComplement U → Adic.IsComplementDim U d → ∃ V : OpenPart S, ¬ V.1 ≤ U.1 ∧
        (∀ j > -(d : ℤ), IsTorsion ℓ ((Adic.closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙
          Adic.closedImage F E U ⋙ Adic.restriction F E V).obj L)) ∧
        ∀ j < -(d : ℤ), IsTorsion ℓ ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙
          Adic.closedImage F E U ⋙ Adic.restriction F E V).obj L) :=
  forall₄_congr fun U _ _ _ ↦ exists_congr fun V ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun j _ ↦
      (isTorsion_adicι_iff (nonempty_homology_closedRestriction_iso F E U V j)).symm)
    (forall₂_congr fun j _ ↦
      (isTorsion_adicι_iff (nonempty_homology_closedSupport_iso F E U V j)).symm)

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

instance (P : ObjectProperty (Plus (Adic.ModuleSystem S F E))) :
    (Adic.HasLattice P).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsClosedUnderIsomorphisms

instance : (Adic.IsPerverse (S := S) (F := F) (E := E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsClosedUnderIsomorphisms

instance (v : ℤ) : (Adic.IsPure (S := S) (F := F) (E := E) v).IsClosedUnderIsomorphisms :=
  inferInstanceAs (Adic.HasLattice _ ⊓ Adic.HasLattice _).IsClosedUnderIsomorphisms

/-- The degrees of the complex on the variety may be computed from Weil systems. -/
theorem hasPerverseDegrees_forgetGroup_iff
    {L : (Adic.constructibleComplex S F E).FullSubcategory} :
    HasPerverseDegrees ℓ
        ((adicι S.spaceStack F E).mapDerivedPlus.obj ((Adic.forgetGroup S F E).obj L).obj) ↔
      HasPerverseDegrees ℓ ((Weil.inverseImage F S.isSmooth_fromSpace
        (IntegerRing E)).mapDerivedPlus.obj ((adicι S F E).mapDerivedPlus.obj L.obj)) := by
  let i : adicInverseImage F S.isSmooth_fromSpace E ⋙ adicι _ F E ≅
    adicι S F E ⋙ Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E) := .refl _
  exact (HasPerverseDegrees ℓ).prop_iff_of_iso ((derivedSquare i).app L.obj)

variable (S F E) in
/-- A complex on the quotient of a variety is perverse if and only if it has a lattice that has the
degrees of a perverse complex on the variety. -/
theorem isPerverse_eq : Adic.IsPerverse (S := S) (F := F) (E := E) =
    Adic.HasLattice ((HasPerverseDegrees ℓ).inverseImage ((adicι S F E).mapDerivedPlus ⋙
      (Weil.inverseImage F S.isSmooth_fromSpace (IntegerRing E)).mapDerivedPlus)) :=
  congrArg (fun P ↦ (ObjectProperty.map P (Adic.ofLattice S F E)).retractClosure)
    (funext fun _ ↦ propext
      (hasPerverseDegrees_adicι_iff.symm.trans hasPerverseDegrees_forgetGroup_iff))

/-- A complex of `ℓ`-adic systems is perverse, if the complex of Weil systems on the variety has the
degrees of a perverse complex. -/
theorem isPerverse_ofLattice {L : (Adic.constructibleComplex S F E).FullSubcategory}
    (h : HasPerverseDegrees ℓ ((Weil.inverseImage F S.isSmooth_fromSpace _).mapDerivedPlus.obj
      ((adicι S F E).mapDerivedPlus.obj L.obj))) :
    Adic.IsPerverse ((Adic.ofLattice S F E).obj L) := by
  rw [isPerverse_eq]
  exact ObjectProperty.le_retractClosure _ _ (ObjectProperty.prop_map_obj _ _ h)

/-- A complex of `ℓ`-adic systems is pure, if the complex of Weil systems has the weights of a pure
complex. -/
theorem isPure_ofLattice [Fact S.HasSmoothSpace] {v : ℤ}
    {L : (Adic.constructibleComplex S F E).FullSubcategory}
    (h : ∀ j, HasPointwiseWeights
      ((Plus.homologyFunctor _ j).obj ((adicι S F E).mapDerivedPlus.obj L.obj)) (Set.Iic (v + j)))
    (h' : ∀ j, HasPointwiseWeights ((Weil.dualHomology S F _ ℓ j).obj
      (.op ((adicι S F E).mapDerivedPlus.obj L.obj))) (Set.Iic (-v + j))) :
    Adic.IsPure v ((Adic.ofLattice S F E).obj L) :=
  ⟨ObjectProperty.le_retractClosure _ _ (ObjectProperty.prop_map_obj _ _ fun j ↦
    (h j).of_iso (((adicι S F E).mapDerivedPlusHomologyIso j).symm.app L.obj)),
  Adic.hasWeightGE_iff.2 (ObjectProperty.le_retractClosure _ _ (ObjectProperty.prop_map_obj _ _
    ((Adic.hasChartWeights_iff L.property).1
      (Adic.hasChartWeights_of_dualHomology L.property h'))))⟩

end

end FurtherNotions.WebsterWilliamson
