import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualCones
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DualSupports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FixedElements
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Orthogonality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureSupportSums

/-!
# Maps to complexes with pure sections with support

There are no maps from a complex of weights at most `a` to a complex of larger weights, if a shift
makes both perverse, and the sections of the second complex with support in closed substacks are
pure.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasPureLattice v`: the complexes with a lattice whose sections with
  support in closed substacks are pure.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_hasPureLattice`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- No number has a weight at most `a` and a weight at least `b`, if `a < b`. -/
theorem disjoint_isWeilNumber_of_lt {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {q : ℕ}
    (hq : 1 < q) {a b : ℤ} (h : a < b) :
    Disjoint {α : K | ∃ u ≤ a, IsWeilNumber q u α} {α : K | ∃ u ≥ b, IsWeilNumber q u α} :=
  Set.disjoint_left.2 fun α ⟨u, hu, h₁⟩ ⟨u', hu', h₂⟩ ↦ by
    have := eq_of_isWeilNumber hq h₁ h₂
    lia

/-- A map between representations kills the elements that the second operator fixes, if the first
one has no common eigenvalue on them. -/
theorem map_eq_zero_of_isKilledBy {C : Type*} [Category* C] {K : Type} [Field K] [IsAlgClosed K]
    {A B : Set K} {T : C ⥤ C} {H : C ⥤ Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {X Y : C}
    (hX : IsKilledBy A (H.obj X)) (hY : HasEigenvaluesIn B ((T ⋙ H).obj Y)) (hAB : Disjoint A B)
    (g : X ⟶ T.obj Y) {v : H.obj X} (hv : (H.obj X).ρ (1, .ofAdd 1) v = v) : (H.map g).hom v = 0 :=
  hX.map_eq_zero hY hAB (H.map g) hv

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complexes with a lattice whose sections with support in closed substacks are pure. -/
def HasPureLattice (v : ℤ) : ObjectProperty (Weil.RationalComplex S F E) :=
  ((HasPureSupport S F E v).inverseImage (Weil.latticeComplex S F E).ι).map (Weil.ofLattice S F E)

instance (v : ℤ) : (HasPureLattice v : ObjectProperty
    (Weil.RationalComplex S F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.map _ _).IsClosedUnderIsomorphisms

omit [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] in
/-- The sections with support in a closed substack, on a smaller open part where it agrees with
another one. -/
theorem nonempty_supportCohomology_iso {L : Plus (WeilSystem S F (IntegerRing E))} {j : ℤ}
    {U U' V V' : OpenPart S} (hU : U.1 ≤ U'.1) (hV : V.1 ⊓ U'.1 ≤ U.1) (hV' : V.1 ≤ V'.1) :
    Nonempty ((supportCohomology U V j).obj L ≅
      (extendedPart F _ V).obj ((supportCohomology U' V' j).obj L)) := by
  obtain ⟨e⟩ := nonempty_restriction_support_iso hU hV (F := F) L
  let R := Weil.restriction F V (IntegerRing E)
  have i : (supportCohomology U V j).obj L ≅ (supportCohomology U' V j).obj L :=
    R.leftAdjoint.mapIso ((R.mapDerivedPlusHomologyIso j).symm.app _ ≪≫
      (Plus.homologyFunctor _ j).mapIso e ≪≫ (R.mapDerivedPlusHomologyIso j).app _)
  exact ⟨i ≪≫ (nonempty_supportCohomology_iso_of_le U' hV' j).some⟩

variable {P : GeometricPoint S F} {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint)

/-- The eigenvalues on the stalks of the sections with support in a closed substack. -/
theorem hasEigenvaluesIn_largeSupport {L : (Weil.latticeComplex S F E).FullSubcategory} {a j : ℤ}
    {U V : OpenPart S} (h : pureSystem a ((supportCohomology U V j).obj L.obj))
    (hP : P.point ∈ V.1 F) (hs : s ≠ 0) :
    HasEigenvaluesIn {α | ∃ u ≥ a, IsWeilNumber (Nat.card k ^ s) u α}
      ((largeSupport E U ⋙ largeCohomology φ j).obj
        ((toLarge S F E).obj ((Weil.ofLattice S F E).obj L))) := by
  have := flat_algebraicClosure (E := E)
  obtain ⟨i⟩ := nonempty_largeSupport_iso φ (L := L) U j
  refine ObjectProperty.prop_of_iso _ (i ≪≫ (productRep _ ⋙ extendRep _ _ _).mapIso
    ((extendedStalkIso _ φ hP).symm.app _)).symm (hasEigenvaluesIn_productRep fun α hα ↦ ?_)
  obtain ⟨_, rfl, hα'⟩ := h.2.1.exists_isWeilNumber φ hs hα
  exact ⟨_, le_rfl, hα'⟩

variable {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

/-- There are no maps from a complex of weights at most `a` to a complex of larger weights, if a
shift makes both perverse, and the sections of the second one with support in closed substacks are
pure. -/
theorem eq_zero_of_hasPureLattice (hx : IsAtlas x)
    (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
    {X Y : Weil.RationalComplex S F E} {d : ℤ}
    (hX : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧))
    (hY : Weil.HasLattice (HasPerverseDegrees ℓ) (Y⟦d⟧)) {a b : ℤ} (ha : Weil.HasWeightLE a X)
    (hb : HasPureLattice b Y) (hab : a < b) (f : X ⟶ Y) : f = 0 := by
  refine (toLarge S F E).map_injective ((eq_zero_of_forall_largeSupport hS
    (fun U hU g ↦ ?_) _).trans (Functor.map_zero _ _ _).symm)
  obtain ⟨U', V, m, L, M, hU', h₁, h₂, h₃, ⟨r⟩, ⟨s⟩, hL, hM⟩ :=
    exists_hasDegree_pair hS hd hX hY hU
  obtain ⟨N, hN, ⟨i⟩⟩ := hb
  obtain ⟨V₁, hV₁, hN, -⟩ := hN U' hU'
  obtain ⟨V', hV, hV', hVU⟩ := exists_le_of_isIrreducibleComplement hU' h₂ hV₁
  have hVU' := (inf_le_inf_right _ hV).trans h₃
  obtain ⟨c, hc⟩ := exists_isLE L.property
  have key (j : ℤ) : pureSystem (b + j) ((supportCohomology U V' j).obj N.obj) :=
    have ⟨e⟩ := nonempty_supportCohomology_iso h₁ hVU' hV'
    ObjectProperty.prop_of_iso _ e.symm (pureSystem_extendedPart (hN j) V')
  obtain ⟨t⟩ := nonempty_retract_of_iso (B := LargeComplex S F E) (D := LargeComplex S F E)
    (largeSupportIso F E U) (nonempty_retract_toLarge (.ofIso i.symm)).some
  refine ⟨V', fun h ↦ hVU (h.trans h₁), largeOpen_map_eq_zero_of_hasDegree r s h₁ hVU' hc
    (hL.mono hV) (hM.mono hV) (by omega) ?_⟩
  refine largeHomology_map_eq_zero hx (cohomologyProperty_uniformSystem L.property _)
    (isNearlyAdic_homology L.property _) (key _).1 r t fun P hP n f hn v ↦ ?_
  have h₄ : HasEigenvaluesIn {α | ∃ u ≥ b + (d - m), IsWeilNumber (Nat.card k ^ n) u α}
      ((largeSupport E U ⋙ largeCohomology f (d - m)).obj ((toLarge S F E).obj Y)) :=
    ObjectProperty.prop_of_iso _
      ((largeSupport E U ⋙ largeCohomology f (d - m)).mapIso ((toLarge S F E).mapIso i))
        (hasEigenvaluesIn_largeSupport f (key (d - m)) hP hn)
  exact map_eq_zero_of_isKilledBy (isKilledBy_of_hasWeightLE ha f hn _) h₄
    (disjoint_isWeilNumber_of_lt (one_lt_pow₀ Finite.one_lt_card hn) (by omega)) _

/-- The degrees and weights of the dual, near a general point of every irreducible closed
substack. -/
theorem HasPureLattice.hasGenericDuals [Fact S.HasSmoothSpace] {X : Weil.RationalComplex S F E}
    {v d : ℤ} (h : HasPureLattice v X) (hd : Weil.HasLattice (HasPerverseDegrees ℓ) (X⟦d⟧)) :
    HasGenericDuals F E d v X := fun U m c hU hm hc ↦ by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  exact HasPureSupport.exists_hasDualBounds hL i.symm hd hU hm hc

end FurtherNotions.WebsterWilliamson
