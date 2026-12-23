import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TwistSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.PieceWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OpenDegree
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistWeights

/-!
# Sums, shifts and twists of complexes with pure sections with support

## Main results

* `FurtherNotions.WebsterWilliamson.HasPureSupport.shift`,
  `FurtherNotions.WebsterWilliamson.HasPureSupport.unitTwist`: the weights of shifts and twists.
* `FurtherNotions.WebsterWilliamson.hasPureSupport_biproduct`: finite sums.
* `FurtherNotions.WebsterWilliamson.HasPureSupports.hasPureSupport`: complexes whose sections with
  support are direct summands of pure complexes.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A property of the objects of an abelian category passes to finite sums, if it passes to
extensions. -/
theorem isClosedUnderFiniteProducts_of_extensions {A : Type*} [Category* A] [Abelian A]
    (P : ObjectProperty A) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderExtensions] : P.IsClosedUnderFiniteProducts :=
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    refine P.prop_of_iso ?_ (P.prop_biprod (p.prop_diag_obj (.mk .left))
      (p.prop_diag_obj (.mk .right)))
    exact biprod.isoProd _ _ ≪≫ IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)⟩
  .mk'

/-- Finite sums, for a property that passes to the middle object of an exact sequence. -/
theorem prop_biproduct_of_isClosedUnderExact {A : Type*} [Category* A] [Abelian A]
    (P : ObjectProperty A) [IsClosedUnderExact P] [P.ContainsZero] {ι : Type} [Finite ι] {X : ι → A}
    [HasBiproduct X] (h : ∀ i, P (X i)) : P (⨁ X) := by
  have : P.IsClosedUnderExtensions := ⟨fun {T} hT h₁ h₃ ↦ by
    obtain ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
    exact IsClosedUnderExact.prop_of_exact (f₁ := (0 : Z ⟶ T.X₁)) (f₄ := (0 : T.X₃ ⟶ Z))
      (w₁ := zero_comp) (w₃ := comp_zero) ((ShortComplex.exact_iff_mono _ rfl).2 hT.mono_f) hT.exact
        ((ShortComplex.exact_iff_epi _ rfl).2 hT.epi_g) hZ' h₁ h₃ hZ'⟩
  have := isClosedUnderFiniteProducts_of_extensions P
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) h

/-- The value of an additive functor on a finite sum is zero, if those on the summands are. -/
theorem isZero_obj_biproduct {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (G : A ⥤ B) [G.Additive] {ι : Type} [Finite ι] {X : ι → A} [HasBiproduct X]
    (h : ∀ i, IsZero (G.obj (X i))) : IsZero (G.obj (⨁ X)) := by
  have := Fintype.ofFinite ι
  rw [IsZero.iff_id_eq_zero, ← G.map_id, ← biproduct.total, G.map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ (G.map_comp _ _).trans
    (by rw [(h i).eq_of_tgt (G.map (biproduct.π X i)) 0, zero_comp])

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F]

section

variable {R : Type} [CommRing R]

/-- The sections of a complex with support outside `U`, restricted to `V`. -/
theorem nonempty_extendedPart_toSystem_iso (U V : OpenPart S) (j : ℤ)
    (K : Plus (Charts.WeilSheaf S F R)) :
    Nonempty ((extendedPart F R V).obj ((Plus.homologyFunctor _ j).obj
      ((supportPart F R U).rightDerivedFunctorPlus.obj ((toSystem S F R).mapDerivedPlus.obj K))) ≅
        (Plus.homologyFunctor _ j).obj ((Charts.closedPart F R U true ⋙
          Charts.extension F R V false ⋙ (toSystem S F R).mapDerivedPlus).obj K)) := by
  obtain ⟨e⟩ := nonempty_support_toSystem_iso F R U
  obtain ⟨e'⟩ := nonempty_extension_toSystem_iso F R V false
  exact ⟨(homologyExtensionIso F R V _ j).symm ≪≫ (Plus.homologyFunctor _ j).mapIso
    (((Weil.restriction F V R).mapDerivedPlus ⋙ Weil.extension F R V false).mapIso (e.symm.app K) ≪≫
      (e'.symm.app _))⟩

/-- The sections of a twisted complex with support in closed substacks. -/
theorem nonempty_supportPart_unitTwist_iso (U : OpenPart S) (u : Rˣ) :
    Nonempty ((Weil.unitTwist S F u).mapDerivedPlus ⋙ (supportPart F R U).rightDerivedFunctorPlus ≅
      (supportPart F R U).rightDerivedFunctorPlus ⋙ (Weil.unitTwist S F u).mapDerivedPlus) := by
  let α := (unitTwistRestrictionIso (F := F) U u).symm
  have : (kernelMap α).Additive := { }
  let c : Weil.closedImage F R U ⋙ Weil.unitTwist S F u ≅ kernelMap α ⋙ Weil.closedImage F R U :=
    Iso.refl _
  obtain ⟨e⟩ := nonempty_rightAdjoint_square c
  obtain ⟨i⟩ := nonempty_rightAdjoint_rightDerived_iso
    (Adjunction.ofIsLeftAdjoint (Weil.restriction F U R))
  exact ⟨(Functor.isoWhiskerRight i.symm _ ≪≫ compSquare e (derivedSquare c) ≪≫
    Functor.isoWhiskerLeft _ i).symm⟩

/-- The restriction of a twist to an open substack, extended by zero. -/
def extendedPartTwistIso (V : OpenPart S) (u : Rˣ) :
    Weil.unitTwist S F u ⋙ extendedPart F R V ≅ extendedPart F R V ⋙ Weil.unitTwist S F u :=
  let α := (unitTwistRestrictionIso (F := F) V u).symm
  (compSquare α (leftAdjointSquare α)).symm

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

section

variable {a : ℤ}

instance : (pureSystem a : ObjectProperty (WeilSystem S F (IntegerRing E))).IsStableUnderRetracts
    where
  of_retract r h := ⟨ObjectProperty.prop_of_retract _ r h.1,
    h.2.1.of_comp_eq one_ne_zero (r.retract.trans (one_smul _ _).symm), fun P ↦
      ObjectProperty.prop_of_retract (IsNearlyAdic _) (r.map (stalkSystem P.toPoint)) (h.2.2 P)⟩

variable {W : WeilSystem S F (IntegerRing E)}

/-- The restriction to an open part, extended by zero. -/
theorem pureSystem_extendedPart (h : pureSystem a W) (V : OpenPart S) :
    pureSystem a ((extendedPart F _ V).obj W) := by
  refine ⟨uniformSystem_leftAdjoint V h.1,
    hasStalkWeights_leftAdjoint_iff.2 (h.2.1.restriction V), fun P ↦ ?_⟩
  by_cases hP : P.point ∈ V.1 F
  · exact ObjectProperty.prop_of_iso (IsNearlyAdic _) ((Endofunctor.Algebra.forget _).mapIso
      ((extendedStalkIso _ (n := 0) (.refl P.toPoint) hP).symm.app W)) (h.2.2 P)
  · exact isNearlyAdic_of_isZero (Functor.isZero _ fun m ↦ isZero_sheafFiber_leftAdjoint hP _ m)

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The weights of a twist. -/
theorem pureSystem_unitTwist (h : pureSystem a W) {r : (IntegerRing E)ˣ}
    (hr : (r : IntegerRing E) ^ 2 = Nat.card k) (d : ℤ) :
    pureSystem (a + d) ((Weil.unitTwist S F (r ^ d)).obj W) :=
  ⟨h.1, isPointwisePure_iff.1 ((isPointwisePure_iff.2 h.2.1).unitTwist hr d), h.2.2⟩

/-- Finite sums. -/
theorem pureSystem_biproduct {ι : Type} [Finite ι] {W : ι → WeilSystem S F (IntegerRing E)}
    [HasBiproduct W] (h : ∀ i, pureSystem a (W i)) : pureSystem a (⨁ W) := by
  have := Fintype.ofFinite ι
  refine ⟨prop_biproduct_of_isClosedUnderExact _ fun i ↦ (h i).1, .of_total (biproduct.π W)
    (biproduct.ι W) biproduct.total fun i ↦ (h i).2.1, fun P ↦ ?_⟩
  let A : ObjectProperty (ℕᵒᵖ ⥤ ModuleCat (IntegerRing E)) := IsNearlyAdic (ℓ : IntegerRing E)
  exact prop_biproduct_of_isClosedUnderExact (A.inverseImage (stalkSystem P.toPoint))
    fun i ↦ (h i).2.2 P

end

variable {v : ℤ} {L : Plus (WeilSystem S F (IntegerRing E))}

instance : (HasPureSupport S F E v).IsClosedUnderIsomorphisms where
  of_iso e h U hU := (h U hU).imp fun V ⟨hV, h, b, hb⟩ ↦
    ⟨hV, fun j ↦ ObjectProperty.prop_of_iso _ ((supportCohomology U V j).mapIso e) (h j), b,
      fun j hj ↦ (hb j hj).of_iso ((supportCohomology U V j).mapIso e.symm)⟩

/-- A shift adds to the weights. -/
theorem HasPureSupport.shift (h : HasPureSupport S F E v L) (d : ℤ) :
    HasPureSupport S F E (v + d) (L⟦d⟧) := fun U hU ↦ by
  let _ := (supportPart F (IntegerRing E) U).rightDerivedPlusCommShift
  obtain ⟨V, hV, h, b, hb⟩ := h U hU
  let i (j : ℤ) : (supportCohomology U V j).obj (L⟦d⟧) ≅ (supportCohomology U V (d + j)).obj L :=
    (extendedPart F _ V).mapIso ((Plus.homologyFunctor _ j).mapIso
      (((supportPart F _ U).rightDerivedFunctorPlus.commShiftIso d).app L) ≪≫
        (homologyShiftIso _ d j).app _)
  refine ⟨V, hV, fun j ↦ ObjectProperty.prop_of_iso _ (i j).symm ?_, b - d,
    fun j hj ↦ (hb (d + j) (by lia)).of_iso (i j)⟩
  rw [add_assoc]
  exact h (d + j)

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The sections of a twisted complex with support in closed substacks. -/
theorem nonempty_supportCohomology_unitTwist_iso (U V : OpenPart S) (j : ℤ) (u : (IntegerRing E)ˣ) :
    Nonempty ((supportCohomology U V j).obj ((Weil.unitTwist S F u).mapDerivedPlus.obj L) ≅
      (Weil.unitTwist S F u).obj ((supportCohomology U V j).obj L)) := by
  obtain ⟨e⟩ := nonempty_supportPart_unitTwist_iso (F := F) U u
  let X := (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj L
  have i₁ : (Plus.homologyFunctor _ j).obj ((supportPart F _ U).rightDerivedFunctorPlus.obj
      ((Weil.unitTwist S F u).mapDerivedPlus.obj L)) ≅
        (Weil.unitTwist S F u).obj ((Plus.homologyFunctor _ j).obj X) :=
    (Plus.homologyFunctor _ j).mapIso (e.app L) ≪≫
      ((Weil.unitTwist S F u).mapDerivedPlusHomologyIso j).app X
  have i₂ := (extendedPartTwistIso V u).app ((Plus.homologyFunctor _ j).obj X)
  exact ⟨(extendedPart F _ V).mapIso i₁ ≪≫ i₂⟩

/-- A twist by a power of a square root of the number of elements of `k` adds to the weights. -/
theorem HasPureSupport.unitTwist (h : HasPureSupport S F E v L) {r : (IntegerRing E)ˣ}
    (hr : (r : IntegerRing E) ^ 2 = Nat.card k) (d : ℤ) :
    HasPureSupport S F E (v + d) ((Weil.unitTwist S F (r ^ d)).mapDerivedPlus.obj L) :=
  fun U hU ↦ by
    obtain ⟨V, hV, h, b, hb⟩ := h U hU
    refine ⟨V, hV, fun j ↦ ?_, b, fun j hj ↦ ?_⟩ <;>
      obtain ⟨i⟩ := nonempty_supportCohomology_unitTwist_iso (L := L) U V j (r ^ d)
    · rw [add_right_comm]
      exact ObjectProperty.prop_of_iso _ i.symm (pureSystem_unitTwist (h j) hr d)
    · exact ((Weil.unitTwist S F (r ^ d)).map_isZero (hb j hj)).of_iso i

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- The sections with support in a closed substack on a smaller open part. -/
theorem nonempty_supportCohomology_iso_of_le (U : OpenPart S) {V V' : OpenPart S} (h : V'.1 ≤ V.1)
    (j : ℤ) : Nonempty ((supportCohomology U V' j).obj L ≅
      (extendedPart F _ V').obj ((supportCohomology U V j).obj L)) :=
  have := isIso_restriction_counit (IntegerRing E) h ((Plus.homologyFunctor _ j).obj
    ((supportPart F _ U).rightDerivedFunctorPlus.obj L))
  ⟨(Weil.restriction F V' _).leftAdjoint.mapIso (@asIso _ _ _ _ _ this).symm⟩

/-- Finite sums. -/
theorem hasPureSupport_biproduct {ι : Type} [Finite ι]
    {L : ι → Plus (WeilSystem S F (IntegerRing E))} [HasBiproduct L]
    (h : ∀ i, HasPureSupport S F E v (L i)) : HasPureSupport S F E v (⨁ L) := fun U hU ↦ by
  choose V hV h b hb using fun i ↦ h i U hU
  obtain ⟨V', hV', hVT⟩ := exists_forall_le_of_isIrreducibleComplement hU (Set.finite_range V)
    (Set.forall_mem_range.2 hV)
  obtain ⟨b', hb'⟩ := (Set.finite_range b).bddAbove
  have e (i : ι) := nonempty_supportCohomology_iso_of_le (L := L i) U (hVT _ ⟨i, rfl⟩)
  refine ⟨V', hV', fun j ↦ ?_, b', fun j hj ↦ isZero_obj_biproduct _ fun i ↦ ?_⟩
  · have := (supportCohomology (F := F) (E := E) U V' j).hasBiproduct_of_preserves L
    exact ObjectProperty.prop_of_iso _ ((supportCohomology U V' j).mapBiproduct L).symm
      (pureSystem_biproduct fun i ↦ ObjectProperty.prop_of_iso _ (e i j).some.symm
        (pureSystem_extendedPart (h i j) V'))
  · exact ((extendedPart F _ V').map_isZero
      (hb i j ((hb' ⟨i, rfl⟩).trans_lt hj))).of_iso (e i j).some

/-- Complexes whose sections with support are direct summands of pure complexes. -/
theorem HasPureSupports.hasPureSupport [S.IsAlgebraic]
    {K : Plus (Charts.WeilSheaf S F (IntegerRing E))} (h : HasPureSupports v K) :
    HasPureSupport S F E v ((toSystem S F _).mapDerivedPlus.obj K) := fun U hU ↦ by
  obtain ⟨V, hV, X, hX, ⟨r⟩⟩ := h U hU.1
  obtain ⟨G, -, ⟨i⟩⟩ := exists_extension_false_iso F V (IntegerRing E)
  obtain ⟨e₁⟩ := nonempty_extension_toSystem_iso F (IntegerRing E) V false
  obtain ⟨e₂⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E) U false
  let X' := (toSystem S F (IntegerRing E)).mapDerivedPlus.obj X
  have hX' : Weil.latticeComplex S F E X' := (Weil.inverseImage_latticeComplex S F E).ge _ hX.1
  obtain ⟨b, hb⟩ := exists_isLE hX'
  have r' (j : ℤ) : Retract ((supportCohomology U V j).obj
      ((toSystem S F _).mapDerivedPlus.obj K)) ((extendedPart F _ V).obj
        ((closedQuotient F _ U).obj ((Plus.homologyFunctor _ j).obj X'))) :=
    ((Retract.ofIso (nonempty_extendedPart_toSystem_iso U V j K).some).trans
      ((((Retract.ofIso (i.app _)).trans (r.map G)).trans (Retract.ofIso (i.symm.app _))).map
        ((toSystem S F _).mapDerivedPlus ⋙ Plus.homologyFunctor _ j))).trans
          (Retract.ofIso ((Plus.homologyFunctor _ j).mapIso (e₁.app _) ≪≫
            homologyExtensionIso F _ V _ j ≪≫ (extendedPart F _ V).mapIso
              ((Plus.homologyFunctor _ j).mapIso (e₂.app X) ≪≫
                (nonempty_homology_closedPart_iso U _ j).some)))
  refine ⟨V, hV, fun j ↦ ObjectProperty.prop_of_retract _ (r' j) (pureSystem_extendedPart
    ⟨uniformSystem_closedQuotient U (cohomologyProperty_uniformSystem hX' j),
      ((hX.2 j).closedPart U).of_iso (nonempty_homology_closedPart_iso U X' j).some.symm, fun P ↦
        isNearlyAdic_closedQuotient U (isNearlyAdic_homology hX' j P)⟩ V), b,
          fun j hj ↦ .of_mono (r' j).i ?_⟩
  exact (extendedPart F _ V).map_isZero ((closedQuotient F _ U).map_isZero
    (Plus.isZero_homology_of_isLE X' b j hj))

end FurtherNotions.WebsterWilliamson
