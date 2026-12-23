import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseFiltrations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PureSupportSums
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Perverse

/-!
# The pages of a perverse sheaf with given graded pieces

Let a constructible `ℓ`-adic complex have a filtration whose graded pieces are pure, and perverse
after a common shift. Then the half twists of the complex have the weight filtration of a perverse
sheaf, and all such filtrations have the same pages. The second page is the homology of the complex
of the hypercohomology of the graded pieces.

Perverse complexes are tested on the space of the quotient, and the uniqueness is about the degrees on
the quotient itself.

## Main definitions

* `FurtherNotions.WebsterWilliamson.HasShiftedQuotientDegrees W n`: the shifts by `n` of the complex and of
  the graded pieces of `W` have the degrees of perverse complexes on the quotient itself.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_isPerverse`: the uniqueness of the filtration.
* `FurtherNotions.WebsterWilliamson.exists_isPerverse_page`: its existence and the second page.
-/

open CategoryTheory DerivedCategory Functor Limits Triangulated WebsterWilliamson QuotientStack
open WebsterWilliamson.SpectralObject StatementNotions.WebsterWilliamson
open Supplements.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [S.IsAlgebraic] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {r : SquareRoot E k} {d : ℤ}

/-- The functor `⟨d⟩` does not change the weights of the sections with support in closed substacks.
-/
theorem hasPureSupport_latticeTwistShift {X : (Adic.constructibleComplex S F E).FullSubcategory}
    {v : ℤ} (h : HasPureSupport S F E v ((adicι S F E).mapDerivedPlus.obj X.obj)) :
    HasPureSupport S F E v
      ((adicι S F E).mapDerivedPlus.obj ((latticeTwistShift r d).obj X).obj) := by
  let I := (adicι S F E).mapDerivedPlus
  have i₁ : I.obj ((latticeTwistShift r d).obj X).obj ≅
      (I.obj ((Adic.latticeTwist S F r d).obj X).obj)⟦d⟧ :=
    I.mapIso (((Adic.constructibleComplex S F E).ι.commShiftIso d).app _) ≪≫
      (I.commShiftIso d).app _
  have i₂ : I.obj ((Adic.latticeTwist S F r d).obj X).obj ≅
      (Weil.unitTwist S F (r.1 ^ (-d))).mapDerivedPlus.obj (I.obj X.obj) :=
    (((Adic.sheafTwist S F r d).mapDerivedPlusComp (adicι S F E)).symm ≪≫
      (adicι S F E).mapDerivedPlusComp (Weil.unitTwist S F (r.1 ^ (-d)))).app X.obj
  exact ObjectProperty.prop_of_iso _ (i₁ ≪≫ (shiftFunctor _ d).mapIso i₂).symm
    (neg_add_cancel_right v d ▸ (h.unitTwist r.2 (-d)).shift d)

/-- A shift of a half twist has the degrees of a perverse complex on the quotient, if the
corresponding shift of the complex has. -/
theorem hasPerverseDegrees_shift_latticeTwistShift_obj
    {X : (Adic.constructibleComplex S F E).FullSubcategory} {m n : ℤ}
    (h : HasPerverseDegrees ℓ (((adicι S F E).mapDerivedPlus.obj X.obj)⟦m⟧)) (hn : d + n = m) :
    HasPerverseDegrees ℓ
      (((adicι S F E).mapDerivedPlus.obj ((latticeTwistShift r d).obj X).obj)⟦n⟧) := by
  let I := (adicι S F E).mapDerivedPlus
  let Y := I.obj ((Adic.latticeTwist S F r d).obj X).obj
  have i₁ : I.obj ((latticeTwistShift r d).obj X).obj ≅ Y⟦d⟧ :=
    I.mapIso (((Adic.constructibleComplex S F E).ι.commShiftIso d).app _) ≪≫
      (I.commShiftIso d).app _
  have i₂ : I.obj ((Adic.sheafTwist S F r d).mapDerivedPlus.obj (X.obj⟦m⟧)) ≅ Y⟦m⟧ :=
    I.mapIso (((Adic.sheafTwist S F r d).mapDerivedPlus.commShiftIso m).app X.obj) ≪≫
      (I.commShiftIso m).app ((Adic.sheafTwist S F r d).mapDerivedPlus.obj X.obj)
  have i₃ : Y⟦m⟧ ≅ Y⟦d⟧⟦n⟧ := (shiftFunctorAdd' _ d n m hn).app Y
  have h₁ : HasPerverseDegrees ℓ ((adicι S F E).mapDerivedPlus.obj (X.obj⟦m⟧)) :=
    ObjectProperty.prop_of_iso _ (((adicι S F E).mapDerivedPlus.commShiftIso m).app X.obj).symm h
  exact ObjectProperty.prop_of_iso _ (i₂ ≪≫ i₃ ≪≫ (shiftFunctor _ n).mapIso i₁.symm)
    (hasPerverseDegrees_sheafTwist h₁ r d)

variable {A : (Adic.constructibleComplex S F E).FullSubcategory}
  {N : CochainComplex (Adic.constructibleComplex S F E).FullSubcategory ℤ}
  {K : Adic.RationalComplex S F E} {W W' : Adic.PureFiltration K}
  (i : gradedComplex W.toSpectralObject antitone_coe_neg ≅
    ((Adic.ofLattice S F E).mapHomologicalComplex _).obj
      (((latticeTwistShift r d).mapHomologicalComplex _).obj N))
  (hN : ∀ p, HasPureSupport S F E 0 ((adicι S F E).mapDerivedPlus.obj (N.X p).obj))

include i hN in
/-- The sections of the graded pieces of the weight filtration with support in closed substacks are
pure. -/
theorem hasPureLattice_graded (v : ℤ) :
    HasPureLattice v ((toWeilRational S F E).obj (W.graded v)) := by
  obtain ⟨j⟩ := nonempty_graded_iso_shift i v
  let X := (latticeTwistShift r d).obj (N.X (-v))
  have e : W.graded v ≅ (Adic.ofLattice S F E).obj (X⟦v⟧) :=
    j ≪≫ ((Adic.ofLattice S F E).commShiftIso v).symm.app X
  have h := (hasPureSupport_latticeTwistShift (r := r) (d := d) (hN (-v))).shift v
  rw [zero_add] at h
  have h' : HasPureSupport S F E v ((adicι S F E).mapDerivedPlus.obj (X⟦v⟧).obj) :=
    ObjectProperty.prop_of_iso _ ((adicι S F E).mapDerivedPlus.mapIso
      (((Adic.constructibleComplex S F E).ι.commShiftIso v).app X) ≪≫
        ((adicι S F E).mapDerivedPlus.commShiftIso v).app X.obj).symm h
  exact ⟨(toWeilLattice S F E).obj (X⟦v⟧), h',
    ⟨(ofLatticeWeilIso S F).symm.app _ ≪≫ (toWeilRational S F E).mapIso e.symm⟩⟩

include i in
/-- The graded pieces of the weight filtration have the degrees of perverse complexes on the quotient
after a common shift, if the given pieces have. -/
theorem hasLattice_perverseDegrees_shift_graded {e : ℤ}
    (hN' : ∀ p, HasPerverseDegrees ℓ (((adicι S F E).mapDerivedPlus.obj (N.X p).obj)⟦e - p⟧))
    (v : ℤ) : Weil.HasLattice (HasPerverseDegrees ℓ)
      ((toWeilRational S F E).obj ((W.graded v)⟦e - d⟧)) := by
  obtain ⟨j⟩ := nonempty_graded_iso_shift i v
  let X := (latticeTwistShift r d).obj (N.X (-v))
  have j₁ : W.graded v ≅ ((Adic.ofLattice S F E).obj X)⟦v⟧ := j
  have j₂ : (W.graded v)⟦e - d⟧ ≅ (Adic.ofLattice S F E).obj (X⟦v + (e - d)⟧) :=
    (shiftFunctor _ (e - d)).mapIso j₁ ≪≫
      ((shiftFunctorAdd' _ v (e - d) (v + (e - d)) rfl).app ((Adic.ofLattice S F E).obj X)).symm ≪≫
        ((Adic.ofLattice S F E).commShiftIso (v + (e - d))).symm.app X
  have h : HasPerverseDegrees ℓ
      ((adicι S F E).mapDerivedPlus.obj (X⟦v + (e - d)⟧).obj) :=
    ObjectProperty.prop_of_iso _ ((adicι S F E).mapDerivedPlus.mapIso
      (((Adic.constructibleComplex S F E).ι.commShiftIso (v + (e - d))).app X) ≪≫
        ((adicι S F E).mapDerivedPlus.commShiftIso (v + (e - d))).app X.obj).symm
      (hasPerverseDegrees_shift_latticeTwistShift_obj (hN' (-v)) (by lia))
  exact ⟨_, ⟨(toWeilLattice S F E).obj (X⟦v + (e - d)⟧), h, ⟨(ofLatticeWeilIso S F).symm.app _⟩⟩,
    ⟨.ofIso ((toWeilRational S F E).mapIso j₂)⟩⟩

/-- The shifts by `n` of the complex and of the graded pieces have the degrees of perverse complexes
on the quotient itself. -/
def HasShiftedQuotientDegrees {K : Adic.RationalComplex S F E} (W : Adic.PureFiltration K)
    (n : ℤ) : Prop :=
  Weil.HasLattice (HasPerverseDegrees ℓ) ((toWeilRational S F E).obj (K⟦n⟧)) ∧
    ∀ v : ℤ, Weil.HasLattice (HasPerverseDegrees ℓ)
      ((toWeilRational S F E).obj ((W.graded v)⟦n⟧))

variable {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}
  (hx : IsAtlas x) (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
  (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
  (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c)

include i hN hx hS hd hG in
/-- **Uniqueness of the weight filtration** of a shifted perverse sheaf on the quotient. -/
theorem nonempty_iso_of_isPerverse [Fact S.HasSmoothSpace] {m n : ℤ}
    (hW : HasShiftedQuotientDegrees W m) (hW' : HasShiftedQuotientDegrees W' n) :
    Nonempty (W'.toSpectralObject ≅ W.toSpectralObject) := by
  let G := toWeilRational S F E
  have h {V : Adic.PureFiltration K} {n : ℤ} (hV : HasShiftedQuotientDegrees V n)
      {Q : ℤ → ObjectProperty (Weil.RationalComplex S F E)}
      (hQ : ∀ v X, Adic.IsPure v X → Q v (G.obj X)) :
      IsFiltration (Weil.HasLattice (HasPerverseDegrees ℓ)) Q (G.obj K)
        (V.toSpectralObject.mapTriangulatedFunctor G) := by
    have h₀ : IsFiltration ((Weil.HasLattice (HasPerverseDegrees ℓ)).inverseImage
        (toWeilRational S F E)) Adic.IsPure K V.toSpectralObject :=
      ⟨⟨V.iso⟩, V.finite, ⟨n, hV.1, hV.2⟩, V.isPure⟩
    exact IsFiltration.map G h₀ (fun _ h ↦ h) hQ (.refl _)
  exact (nonempty_iso_of_isFiltration hx hS hd hG (h hW' fun _ _ ↦ isPure_toWeilRational)
    (h hW fun _ _ h ↦ hasWeightLE_toWeilRational h.1) (hasPureLattice_graded i hN)).map
      (G.mapTriangulatedSpectralObject EInt).preimageIso

/-- Weight filtrations with isomorphic spectral objects have isomorphic pages. -/
theorem nonempty_page_iso_of_iso (e : W'.toSpectralObject ≅ W.toSpectralObject) (m j a l : ℤ)
    (hm : 1 ≤ m) : Nonempty (W'.page m j a l hm ≅ W.page m j a l hm) :=
  (nonempty_spectralSequence_iso (Adic.hypercohomology S F E 0) ⟨e⟩).map fun e ↦
    (weightFunctor (Nat.card k) (j - a)).mapIso
      ((SpectralSequence.pageFunctor _ _ _ m ⋙ HomologicalComplex.eval _ _ (-l, j)).mapIso e)

include hN hx hS hd hG in
/-- **The weight filtrations** of a complex with pure graded pieces that are perverse after a common
shift, on the space and on the quotient. -/
theorem exists_isPerverse_page [Fact S.HasSmoothSpace] (h : IsGradedComplex A N)
    (hN₀ : ∀ p, Adic.IsPure 0 ((Adic.ofLattice S F E).obj (N.X p))) {e : ℤ}
    (hN' : ∀ p, HasPerverseDegrees ℓ (((adicι S F E).mapDerivedPlus.obj (N.X p).obj)⟦e - p⟧))
    {c : ℤ} (hN₁ : ∀ p, HasPerverseDegrees ℓ ((Weil.inverseImage F S.isSmooth_fromSpace
      _).mapDerivedPlus.obj (((adicι S F E).mapDerivedPlus.obj (N.X p).obj)⟦c - p⟧)))
    {M : CochainComplex (Plus (Charts.WeilSheaf S F (IntegerRing E))) ℤ}
    (f : ((toSystem S F (IntegerRing E)).mapDerivedPlus.mapHomologicalComplex _).obj M ≅
      (((Adic.constructibleComplex S F E).ι ⋙
        (adicι S F E).mapDerivedPlus).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)
    (hM : ∀ p, hasSpannedCohomology (AlgebraicClosure ℚ_[ℓ]) S F (IntegerRing E) (M.X p)) :
    (∃ W : Adic.PureFiltration ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj A)),
      W.IsPerverse) ∧
    ∀ W : Adic.PureFiltration ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj A)),
      HasShiftedQuotientDegrees W (e - d) → ∀ j a l : ℤ, Nonempty (W.page 2 j a l ≅
        (((Charts.derivedPushforward S F (IntegerRing E) (d + j) ⋙
          partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) (j - a + d)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M).homology (-l)) := by
  obtain ⟨W, ⟨i⟩⟩ := exists_weightFiltration r d h hN₀
  have hP : W.IsPerverse := by
    refine ⟨c - d, fun _ _ ↦ isPerverse_shift_quotient W.finite fun v ↦ ?_⟩
    obtain ⟨j⟩ := nonempty_graded_iso_shift i v
    exact ObjectProperty.prop_of_iso _ ((shiftFunctorAdd' _ v (c - d) (v + (c - d)) rfl).app _ ≪≫
      (shiftFunctor _ (c - d)).mapIso (j ≪≫ (shiftFunctor _ v).mapIso
        ((ofLatticeTwistShiftIso r d).app (N.X (-v)))).symm)
          (isPerverse_shift_twistShift (hN₁ (-v)) (by lia))
  refine ⟨⟨W, hP⟩, fun W' hW' j a l ↦ ?_⟩
  have hW : HasShiftedQuotientDegrees W (e - d) :=
    ⟨hW'.1, hasLattice_perverseDegrees_shift_graded i hN'⟩
  obtain ⟨e₁⟩ := nonempty_iso_of_isPerverse i hN hx hS hd hG hW hW'
  obtain ⟨e₂⟩ := nonempty_page_iso_of_iso e₁ 2 j a l (by lia)
  obtain ⟨e₃⟩ := nonempty_page_twistShift_iso j W i f hM a l
  exact ⟨e₂ ≪≫ e₃⟩

end FurtherNotions.WebsterWilliamson
