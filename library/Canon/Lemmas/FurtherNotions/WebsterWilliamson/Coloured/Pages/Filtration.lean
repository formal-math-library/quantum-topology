import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeightTwists
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.TwistedSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationTower
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.SpannedPieces
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# Weight filtrations with given graded pieces

A constructible `ℓ`-adic complex with a finite filtration whose graded pieces are pure has a weight
filtration, also after a half twist and a shift. The second page of the chromatographic spectral
sequence is the homology of the complex of the hypercohomology of the graded pieces, which may be
computed for sheaves on the charts.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.latticeTwistShift r d`: the functor `⟨d⟩` on constructible
  complexes.
* `FurtherNotions.WebsterWilliamson.exists_weightFiltration`: the weight filtration.
* `FurtherNotions.WebsterWilliamson.nonempty_page_twistShift_iso`: the second page.
-/

open CategoryTheory Functor Limits DerivedCategory Triangulated WebsterWilliamson
open WebsterWilliamson.SpectralObject StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Functors

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- The values of a functor on shifts, for two functors that commute with shifts. -/
def shiftValuesIso {L : A ⥤ B} {ι : A ⥤ C} {s : A ⥤ A} {s' : B ⥤ B} {s'' : C ⥤ C} {Y : B ⥤ D}
    {B' : Type*} [Category* B'] {H H' : C ⥤ B'} {G : B' ⥤ D} (e : s ⋙ L ≅ L ⋙ s')
    (e' : s ⋙ ι ≅ ι ⋙ s'') (h : L ⋙ Y ≅ ι ⋙ H ⋙ G) (h' : s'' ⋙ H ≅ H') :
    L ⋙ s' ⋙ Y ≅ ι ⋙ H' ⋙ G :=
  isoWhiskerRight e.symm Y ≪≫ isoWhiskerLeft s h ≪≫ isoWhiskerRight e' (H ⋙ G) ≪≫
    isoWhiskerLeft ι (isoWhiskerRight h' G)

/-- The same for a composite with a functor that changes the values by another functor. -/
def twistValuesIso {ι : A ⥤ C} {T s : A ⥤ A} {U s' : C ⥤ C} {H H' : C ⥤ D} {X : D ⥤ D}
    (e : T ⋙ ι ≅ ι ⋙ U) (e' : s ⋙ ι ≅ ι ⋙ s') (h : s' ⋙ H ≅ H') (h' : U ⋙ H' ≅ H' ⋙ X) :
    (T ⋙ s) ⋙ ι ⋙ H ≅ ι ⋙ H' ⋙ X :=
  isoWhiskerRight (compSquare e e') H ≪≫ isoWhiskerLeft (ι ⋙ U) h ≪≫ isoWhiskerLeft ι h'

/-- The complex of the values of a composite of two functors. -/
def mapComplexIso [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D] {L : A ⥤ B}
    {H : B ⥤ D} {G : A ⥤ D} [L.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] (e : L ⋙ H ≅ G) {ι : Type*} {c : ComplexShape ι}
    (N : HomologicalComplex A c) : (H.mapHomologicalComplex c).obj
      ((L.mapHomologicalComplex c).obj N) ≅ (G.mapHomologicalComplex c).obj N :=
  (NatIso.mapHomologicalComplex e c).app N

end Functors

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

instance : (Adic.derivedPushforward S F E 0).ShiftSequence ℤ :=
  letI := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  letI := (ObjectProperty.ι (Adic.IsModule ℓ) ⋙
    Weil.pushforward S F (IntegerRing E)).rightDerivedPlusCommShift
  .leftComp (.refl _) ℤ

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

section Pages

variable (S F E) in
/-- The values of hypercohomology on the shifts of a complex with a lattice. -/
def shiftLatticeIso (j : ℤ) :
    Adic.ofLattice S F E ⋙ shiftFunctor _ j ⋙ Adic.hypercohomology S F E 0 ≅
      (Adic.constructibleComplex S F E).ι ⋙ Adic.derivedPushforward S F E j ⋙
        extendRep _ (AlgebraicClosure ℚ_[ℓ]) _ :=
  shiftValuesIso ((Adic.ofLattice S F E).commShiftIso j)
    ((Adic.constructibleComplex S F E).ι.commShiftIso j) (hypercohomologyLatticeIso S F E 0)
      ((Adic.derivedPushforward S F E 0).shiftIso j 0 j (add_zero j))

variable {N : CochainComplex (Adic.constructibleComplex S F E).FullSubcategory ℤ}

/-- The second page of the chromatographic spectral sequence, if the graded pieces have lattices
whose hypercohomology is spanned by eigenvectors of the Frobenius automorphism. -/
theorem nonempty_page_ofLattice_iso {K : Adic.RationalComplex S F E} (W : Adic.PureFiltration K)
    (e : gradedComplex W.toSpectralObject antitone_coe_neg ≅
      ((Adic.ofLattice S F E).mapHomologicalComplex _).obj N) (j a l : ℤ)
    (hN : ∀ p, IsSpanned ((extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _).obj
      ((Adic.derivedPushforward S F E j).obj (N.X p).obj))) :
    Nonempty (W.page 2 j a l ≅ ((((Adic.constructibleComplex S F E).ι ⋙
      Adic.derivedPushforward S F E j ⋙ partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k)
        (j - a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N).homology (-l)) := by
  let G := (Adic.constructibleComplex S F E).ι ⋙ Adic.derivedPushforward S F E j ⋙
    extendRep _ (AlgebraicClosure ℚ_[ℓ]) _
  obtain ⟨i⟩ := nonempty_homology_weightFunctor_iso (Nat.card k) (j - a)
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) hN (-l)
  let := ShiftSequence.tautological (Adic.hypercohomology S F E 0) ℤ
  exact ⟨(weightFunctor (Nat.card k) (j - a)).mapIso
    (secondPageIso W.toSpectralObject (Adic.hypercohomology S F E 0) (-l) j ≪≫
      (HomologicalComplex.homologyFunctor _ _ (-l)).mapIso
        ((((Adic.hypercohomology S F E 0).shift j).mapHomologicalComplex _).mapIso e ≪≫
          mapComplexIso (shiftLatticeIso S F E j) N)) ≪≫
    i.symm⟩

end Pages

variable (r : SquareRoot E k) (d : ℤ)

instance : (Adic.latticeTwist S F r d).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

instance : (Adic.latticeTwist S F r d).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

/-- The functor `⟨d⟩ = [d](d/2)` on constructible complexes. -/
abbrev latticeTwistShift : (Adic.constructibleComplex S F E).FullSubcategory ⥤
    (Adic.constructibleComplex S F E).FullSubcategory :=
  Adic.latticeTwist S F r d ⋙ shiftFunctor _ d

/-- On a complex with a lattice, the functor `⟨d⟩` is that of the lattice. -/
def ofLatticeTwistShiftIso : latticeTwistShift r d ⋙ Adic.ofLattice S F E ≅
    Adic.ofLattice S F E ⋙ Adic.twistShift S F r d :=
  compSquare (Adic.ofLatticeTwistIso S F r d).symm ((Adic.ofLattice S F E).commShiftIso d)

section Filtration

variable {v : ℤ} {K : Adic.RationalComplex S F E}

theorem isPure_shift (h : Adic.IsPure v K) : Adic.IsPure (v + d) (K⟦d⟧) :=
  ⟨(Adic.hasWeight_shift d).1 h.1, (Adic.hasWeight_shift d).2 h.2⟩

/-- The functor `⟨d⟩` does not change the weights. -/
theorem isPure_twistShift (h : Adic.IsPure v K) :
    Adic.IsPure v ((Adic.twistShift S F r d).obj K) := by
  have h' : Adic.IsPure (v - d) ((Adic.halfTwist S F r d).obj K) :=
    ⟨(Adic.hasWeight_halfTwist r d).1 h.1, (Adic.hasWeight_halfTwist r d).2 h.2⟩
  exact sub_add_cancel v d ▸ isPure_shift d h'

variable {A : (Adic.constructibleComplex S F E).FullSubcategory}
  {N : CochainComplex (Adic.constructibleComplex S F E).FullSubcategory ℤ}

/-- **The weight filtration** of a constructible complex with a finite filtration, after the functor
`⟨d⟩`, if the graded pieces are pure. -/
theorem exists_weightFiltration (h : IsGradedComplex A N)
    (hN : ∀ p, Adic.IsPure 0 ((Adic.ofLattice S F E).obj (N.X p))) :
    ∃ W : Adic.PureFiltration ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj A)),
      Nonempty (gradedComplex W.toSpectralObject antitone_coe_neg ≅
        ((Adic.ofLattice S F E).mapHomologicalComplex _).obj
          (((latticeTwistShift r d).mapHomologicalComplex _).obj N)) := by
  obtain ⟨W, ⟨e⟩, hW, ⟨i⟩⟩ := ((hasFiltrations_plus _).fullSubcategory _).exists_spectralObject_map
    ((h.map (Adic.latticeTwist S F r d)).shift d) (Adic.ofLattice S F E)
  refine ⟨⟨W, e ≪≫ (ofLatticeTwistShiftIso r d).app A, hW, fun v ↦ ?_⟩, ⟨i⟩⟩
  obtain ⟨j⟩ := nonempty_graded_iso_shift i v
  have h' := isPure_shift v (isPure_twistShift r d (hN (-v)))
  rw [zero_add] at h'
  exact (Adic.IsPure v).prop_of_iso
    (j ≪≫ (shiftFunctor _ v).mapIso ((ofLatticeTwistShiftIso r d).app (N.X (-v)))).symm h'

end Filtration

section Twist

variable (j v : ℤ)

/-- The functor `⟨d⟩` changes the degrees of hypercohomology and multiplies the geometric Frobenius
automorphism by a unit. -/
theorem nonempty_sections_twistShift_iso :
    Nonempty (latticeTwistShift r d ⋙ (Adic.constructibleComplex S F E).ι ⋙
      Adic.derivedPushforward S F E j ≅ (Adic.constructibleComplex S F E).ι ⋙
        (adicι S F E).mapDerivedPlus ⋙ Weil.derivedPushforward S F (IntegerRing E) (d + j) ⋙
          repExtension.{1} (IntegerRing E) (r.1 ^ (-d))) := by
  let ι := (Adic.constructibleComplex S F E).ι
  let I := (adicι S F E).mapDerivedPlus
  obtain ⟨e₁⟩ := nonempty_derivedPushforward_iso S F E j
  obtain ⟨e₂⟩ := nonempty_derivedPushforward_unitTwist_iso S F (r.1 ^ (-d)) (d + j)
  have e₃ : Adic.sheafTwist S F r d ⋙ adicι S F E ≅ adicι S F E ⋙ Weil.unitTwist S F (r.1 ^ (-d)) :=
    ObjectProperty.liftCompιIso _ _ _
  let : (Weil.derivedPushforward S F (IntegerRing E) 0).ShiftSequence ℤ :=
    letI := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
    letI := (Weil.pushforward S F (IntegerRing E)).rightDerivedPlusCommShift
    .leftComp (.refl _) ℤ
  exact ⟨isoWhiskerLeft (latticeTwistShift r d ⋙ ι) e₁ ≪≫ twistValuesIso
    (isoWhiskerLeft ι (derivedSquare e₃)) ((ι ⋙ I).commShiftIso d)
      ((Weil.derivedPushforward S F (IntegerRing E) 0).shiftIso d j (d + j) rfl) e₂⟩

/-- The functor `⟨d⟩` changes the degrees and the weights of hypercohomology. -/
theorem nonempty_weights_twistShift_iso :
    Nonempty (latticeTwistShift r d ⋙ (Adic.constructibleComplex S F E).ι ⋙
      Adic.derivedPushforward S F E j ⋙ partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) v ≅
        ((Adic.constructibleComplex S F E).ι ⋙ (adicι S F E).mapDerivedPlus) ⋙
          Weil.derivedPushforward S F (IntegerRing E) (d + j) ⋙
            partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) (v + d)) := by
  obtain ⟨e₁⟩ := nonempty_sections_twistShift_iso (S := S) (F := F) r d j
  obtain ⟨e₂⟩ := nonempty_repExtension_partOfWeight_iso (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    r.2 d v
  have i₁ := isoWhiskerRight e₁ (partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) v)
  have i₂ := isoWhiskerLeft ((Adic.constructibleComplex S F E).ι ⋙ (adicι S F E).mapDerivedPlus ⋙
    Weil.derivedPushforward S F (IntegerRing E) (d + j)) e₂
  exact ⟨i₁ ≪≫ i₂⟩

variable {r d} {K : Adic.RationalComplex S F E} (W : Adic.PureFiltration K)
  {N : CochainComplex (Adic.constructibleComplex S F E).FullSubcategory ℤ}

/-- **The second page** of the chromatographic spectral sequence. The graded pieces come from a
complex `M` of sheaves on the charts, whose hypercohomology is spanned by eigenvectors of the
Frobenius automorphism. -/
theorem nonempty_page_twistShift_iso
    (e : gradedComplex W.toSpectralObject antitone_coe_neg ≅
      ((Adic.ofLattice S F E).mapHomologicalComplex _).obj
        (((latticeTwistShift r d).mapHomologicalComplex _).obj N))
    {M : CochainComplex (Plus (Charts.WeilSheaf S F (IntegerRing E))) ℤ}
    (i : ((toSystem S F (IntegerRing E)).mapDerivedPlus.mapHomologicalComplex _).obj M ≅
      (((Adic.constructibleComplex S F E).ι ⋙
        (adicι S F E).mapDerivedPlus).mapHomologicalComplex (ComplexShape.up ℤ)).obj N)
    (hM : ∀ p, hasSpannedCohomology (AlgebraicClosure ℚ_[ℓ]) S F (IntegerRing E) (M.X p))
    (a l : ℤ) :
    Nonempty (W.page 2 j a l ≅ (((Charts.derivedPushforward S F (IntegerRing E) (d + j) ⋙
      partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) (j - a + d)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M).homology (-l)) := by
  let P := partOfWeight (R := IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (Nat.card k) (j - a + d)
  obtain ⟨e₁⟩ :=
    _root_.WebsterWilliamson.nonempty_derivedPushforward_iso S F (IntegerRing E) (d + j)
  obtain ⟨e₂⟩ := nonempty_sections_twistShift_iso (S := S) (F := F) r d j
  obtain ⟨e₃⟩ := nonempty_weights_twistShift_iso (S := S) (F := F) r d j (j - a)
  have f := nonempty_page_ofLattice_iso W e j a l fun p ↦
    (isSpanned_repExtension (r.1 ^ (-d)) (hM p (d + j))).of_iso ((extendRep _ _ _).mapIso
      ((repExtension.{1} _ _).mapIso (e₁.app _ ≪≫ (Weil.derivedPushforward S F _ _).mapIso
        ((HomologicalComplex.eval _ _ p).mapIso i)) ≪≫ (e₂.app (N.X p)).symm))
  have i₁ := (NatIso.mapHomologicalComplex (isoWhiskerRight e₁ P) (ComplexShape.up ℤ)).app M
  have i₂ := ((Weil.derivedPushforward S F (IntegerRing E) (d + j) ⋙ P).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso i
  have i₃ := (NatIso.mapHomologicalComplex e₃ (ComplexShape.up ℤ)).app N
  exact f.map (· ≪≫ (HomologicalComplex.homologyFunctor _ _ (-l)).mapIso (i₁ ≪≫ i₂ ≪≫ i₃.symm).symm)

end Twist

end FurtherNotions.WebsterWilliamson
