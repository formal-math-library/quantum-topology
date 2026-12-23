import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.GeneralDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Uniqueness
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Web
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.Sums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds
import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf

/-!
# The weight filtrations of the sheaf of a coloured diagram

On the quotient stack of the web of a closed braid, let complexes for all levels of the letters be
given that satisfy the conditions on the strata. If they are pure and perverse after shifts by their
degrees, then the sheaf of the diagram has the weight filtration of a perverse sheaf, and the second
page is the homology of the complex of the hypercohomology of the given complexes.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isPerverse_page_closedBraid`
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack Pretriangulated
open WebsterWilliamson.SpectralObject StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A property of the objects of a triangulated category passes to finite sums, if it passes to the
middle terms of distinguished triangles. -/
theorem prop_biproduct_of_isTriangulatedClosed₂ {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    {ι : Type} [Finite ι] {X : ι → C} [HasBiproduct X] (h : ∀ i, P (X i)) : P (⨁ X) := by
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
        (P.ext_of_isTriangulatedClosed₂ _ (binaryProductTriangle_distinguished _ _)
          (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))⟩
  have : P.IsClosedUnderFiniteProducts := .mk'
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) h

section Shifts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {r : SquareRoot E k} {d : ℤ}

/-- The degrees of a complex on the quotient decide whether a shift of a half twist has the degrees of
a perverse complex on the quotient. -/
theorem hasLattice_perverseDegrees_shift_twistShift
    {X : (Adic.constructibleComplex S F E).FullSubcategory} {m n : ℤ}
    (h : HasPerverseDegrees ℓ (((adicι S F E).mapDerivedPlus.obj X.obj)⟦m⟧)) (hn : d + n = m) :
    Weil.HasLattice (HasPerverseDegrees ℓ) ((toWeilRational S F E).obj
      (((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj X))⟦n⟧)) := by
  let Y := (latticeTwistShift r d).obj X
  have j : ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj X))⟦n⟧ ≅
      (Adic.ofLattice S F E).obj (Y⟦n⟧) :=
    (shiftFunctor _ n).mapIso ((ofLatticeTwistShiftIso r d).symm.app X) ≪≫
      ((Adic.ofLattice S F E).commShiftIso n).symm.app Y
  have h' : HasPerverseDegrees ℓ ((adicι S F E).mapDerivedPlus.obj (Y⟦n⟧).obj) :=
    ObjectProperty.prop_of_iso _ ((adicι S F E).mapDerivedPlus.mapIso
      (((Adic.constructibleComplex S F E).ι.commShiftIso n).app Y) ≪≫
        ((adicι S F E).mapDerivedPlus.commShiftIso n).app Y.obj).symm
      (hasPerverseDegrees_shift_latticeTwistShift_obj h hn)
  exact ⟨_, ⟨(toWeilLattice S F E).obj (Y⟦n⟧), h', ⟨(ofLatticeWeilIso S F).symm.app _⟩⟩,
    ⟨.ofIso ((toWeilRational S F E).mapIso j)⟩⟩

/-- On the quotient of a smooth space, there is a weight filtration with the degrees of the given
pieces, and its pages are those of all weight filtrations that have the degrees of perverse
complexes on the quotient after some shift. -/
theorem exists_hasShiftedQuotientDegrees_page_iso [Fact S.HasSmoothSpace]
    {A : (Adic.constructibleComplex S F E).FullSubcategory}
    {N : CochainComplex (Adic.constructibleComplex S F E).FullSubcategory ℤ} {e : ℤ}
    {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}
    (hx : IsAtlas x) (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
    (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
    (hG : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ c, HasDualStalks F E U c)
    (h : IsGradedComplex A N)
    (hN₀ : ∀ p, Adic.IsPure 0 ((Adic.ofLattice S F E).obj (N.X p)))
    (hN : ∀ p, HasPureSupport S F E 0 ((adicι S F E).mapDerivedPlus.obj (N.X p).obj))
    (hN' : ∀ p, HasPerverseDegrees ℓ (((adicι S F E).mapDerivedPlus.obj (N.X p).obj)⟦e - p⟧)) :
    ∃ W : Adic.PureFiltration ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj A)),
      HasShiftedQuotientDegrees W (e - d) ∧
        ∀ (W' : Adic.PureFiltration
          ((Adic.twistShift S F r d).obj ((Adic.ofLattice S F E).obj A))) (s : ℤ),
          HasShiftedQuotientDegrees W' s → ∀ (m : ℤ) (hm : 1 ≤ m) (j a l : ℤ),
            Nonempty (W'.page m j a l hm ≅ W.page m j a l hm) := by
  have hA : HasPerverseDegrees ℓ (((adicι S F E).mapDerivedPlus.obj A.obj)⟦e⟧) := by
    refine ((h.map ((Adic.constructibleComplex S F E).ι ⋙
      (adicι S F E).mapDerivedPlus)).shift e).prop fun p ↦ ?_
    first
      | exact ObjectProperty.prop_of_iso _ ((shiftFunctorAdd' _ e (-p) (e - p) (by lia)).app
          ((adicι S F E).mapDerivedPlus.obj (N.X p).obj)) (hN' p)
      | exact ObjectProperty.prop_of_iso _ ((shiftFunctorAdd' _ (-p) e (e - p) (by lia)).app
          ((adicι S F E).mapDerivedPlus.obj (N.X p).obj)) (hN' p)
  obtain ⟨W, ⟨i⟩⟩ := exists_weightFiltration r d h hN₀
  have hW : HasShiftedQuotientDegrees W (e - d) :=
    ⟨hasLattice_perverseDegrees_shift_twistShift hA (by lia),
      fun v ↦ hasLattice_perverseDegrees_shift_graded i hN' v⟩
  refine ⟨W, hW, fun W' s hW' m hm j a l ↦ ?_⟩
  obtain ⟨g⟩ := nonempty_iso_of_isPerverse i hN hx hS hd hG hW hW'
  exact nonempty_page_iso_of_iso g m j a l hm

end Shifts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {X : Levels (levelLabels i 0) w →
    Plus (Charts.WeilSheaf ((colouredWeb (levelLabels i 0) w).stack k) F (IntegerRing E))}
  {L : Levels (levelLabels i 0) w → (Adic.constructibleComplex
    ((colouredWeb (levelLabels i 0) w).stack k) F E).FullSubcategory}
  (e : ∀ I, (toSystem _ F _).mapDerivedPlus.obj (X I) ≅ (adicι _ F E).mapDerivedPlus.obj (L I).obj)
  {f : Fin w.length → ∀ I J, X I ⟶ X J} (r : SquareRoot E k)

-- The many functors between the derived categories make the unification long.
set_option maxHeartbeats 2000000 in
include e in
/-- **The second page for the closure of a coloured braid word**, from complexes for all levels of
its letters. After shifts, they have the degrees of perverse complexes on the quotient and on its
space. -/
theorem exists_isPerverse_page_closedBraid
    (hf : IsLetterFamily (letterSign w) (fun I t ↦ ((I t : ℕ) : ℤ)) f)
    (hs : IsExactOnStrata (fun t ↦ _root_.WebsterWilliamson.letterCell (levelLabels i 0) w t k)
      (fun t ↦ (w.get t).2) f)
    (hX : ∀ I ≠ 0, ∀ n, IsZero ((Charts.restriction F _ (webCell i k .univ)).obj
      ((Plus.homologyFunctor _ n).obj (X I))))
    (hL : Nonempty ((L 0).obj ≅ (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E)))
    (h₁ : ∀ I j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj
      ((toSystem _ F _).mapDerivedPlus.obj (X I))) (Set.Iic j))
    (h₂ : ∀ I, HasPureSupport _ F E 0 ((toSystem _ F _).mapDerivedPlus.obj (X I))) {m c : ℤ}
    (h₃ : ∀ I, HasPerverseDegrees ℓ
      (((toSystem _ F _).mapDerivedPlus.obj (X I))⟦m - I.degree⟧))
    (h₄ : ∀ I, hasSpannedCohomology (AlgebraicClosure ℚ_[ℓ]) _ F _ (X I))
    (h₅ : ∀ I, HasPerverseDegrees ℓ ((Weil.inverseImage F
      ((colouredWeb (levelLabels i 0) w).stack k).isSmooth_fromSpace
        (IntegerRing E)).mapDerivedPlus.obj
          (((toSystem _ F _).mapDerivedPlus.obj (X I))⟦c - I.degree⟧))) :
    (∃ W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w i) r), W.IsPerverse) ∧
    ∀ W : Adic.PureFiltration (Adic.diagramSheaf F (closedBraid w i) r), W.IsPerverse →
      ∀ j a l : ℤ, Nonempty (W.page 2 j a l ≅
        (((Charts.derivedPushforward _ F (IntegerRing E) (letterTwist i + j) ⋙
          partOfWeight (AlgebraicClosure ℚ_[ℓ]) (Nat.card k)
            (j - a + letterTwist i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (totalComplex hf.letterSum_eq_zero hf.sum_letterSum_comp)).homology (-l)) := by
  obtain ⟨h, g, hg, hgf, H⟩ := exists_isGradedComplex_webCell e hf hs hX hL
  let W := colouredWeb (levelLabels i 0) w
  let G := (Adic.constructibleComplex (W.stack k) F E).ι ⋙ (adicι (W.stack k) F E).mapDerivedPlus
  let T := (toSystem (W.stack k) F (IntegerRing E)).mapDerivedPlus
  let Q := (Weil.inverseImage F (W.stack k).isSmooth_fromSpace (IntegerRing E)).mapDerivedPlus
  let N := totalComplex hg.letterSum_eq_zero hg.sum_letterSum_comp
  let M := totalComplex hf.letterSum_eq_zero hf.sum_letterSum_comp
  have hS := wellFounded_openPart_web W k
  obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top (W.stack k)
  have hG (U : OpenPart (W.stack k)) (hU : Adic.IsIrreducibleComplement U) :
      ∃ c, HasDualStalks F E U c :=
    exists_hasDualStalks F E (V := V₀) fun h ↦ hU.1 (top_le_iff.1 (hV₀ ▸ h))
  let Λ (p : ℤ) := {I : Levels (levelLabels i 0) w // ∑ t, letterSign w t * ((I t : ℕ) : ℤ) = p}
  let φ (p : ℤ) : G.obj (N.X p) ≅ ⨁ fun I : Λ p ↦ T.obj (X I) :=
    G.mapBiproduct _ ≪≫ biproduct.mapIso fun I ↦ (e I).symm
  have hN (p : ℤ) : HasPureSupport (W.stack k) F E 0
      ((adicι (W.stack k) F E).mapDerivedPlus.obj (N.X p).obj) :=
    ObjectProperty.prop_of_iso _ (φ p).symm (hasPureSupport_biproduct fun I ↦ h₂ I)
  have hd (U : OpenPart (W.stack k)) (hU : Adic.IsIrreducibleComplement U) :
      ∃ m, Adic.IsComplementDim U m :=
    exists_isComplementDim (fun _ _ _ ↦ W.existsUnique_mapPoint) hU.1
  have hN₀ (p : ℤ) : Adic.IsPure 0 ((Adic.ofLattice (W.stack k) F E).obj (N.X p)) :=
    isPure_ofLattice_of_iso hS hG (φ p) (fun I j ↦ by simpa using h₁ I j) fun I ↦ h₂ I
  have hN' (p : ℤ) : HasPerverseDegrees ℓ
      (((adicι (W.stack k) F E).mapDerivedPlus.obj (N.X p).obj)⟦m - p⟧) :=
    (HasPerverseDegrees ℓ).prop_of_iso
      ((shiftFunctor _ (m - p)).mapIso (φ p) ≪≫ (shiftFunctor _ (m - p)).mapBiproduct _).symm
        (prop_biproduct_of_isTriangulatedClosed₂ _ fun I ↦ by
          have h := h₃ I.1
          rwa [← sum_letterSign, I.2] at h)
  have := exists_isPerverse_page (r := r) (d := letterTwist i) (N := N) (hN := hN)
    (hx := W.isAtlas_universalPoint k) (hS := hS) (hd := hd) (hG := hG) H (hN₀ := hN₀) (e := m)
    (hN' := hN')
    (c := c) (hN₁ := fun p ↦ (HasPerverseDegrees ℓ).prop_of_iso
      (Q.mapIso ((shiftFunctor _ (c - p)).mapIso (φ p) ≪≫
        (shiftFunctor _ (c - p)).mapBiproduct _) ≪≫ Q.mapBiproduct _).symm
        (prop_biproduct_of_isTriangulatedClosed₂ _ fun I ↦ by
          have h := h₅ I.1
          rwa [← sum_letterSign, I.2] at h))
    (M := M) (f := hf.mapTotalComplexIso T G hg e fun t I J ↦ by
      rw [show G.map (g t I J) = _ from hgf t I J, Iso.hom_inv_id_assoc])
    (hM := fun p ↦ (hasSpannedCohomology _ _ F _).prop_of_iso
      (biproduct.whiskerEquiv (Finite.equivFin (Λ p)).symm fun _ ↦ Iso.refl _)
        (hasSpannedCohomology_biproduct fun _ ↦ h₄ _))
  obtain ⟨W₀, hW₀, hp⟩ := exists_hasShiftedQuotientDegrees_page_iso (r := r) (d := letterTwist i)
    (N := N) (e := m) (W.isAtlas_universalPoint k) hS hd hG H hN₀ hN hN'
  refine ⟨exists_isPerverse_closedBraid r h this.1, fun V hV j a l ↦ ?_⟩
  obtain ⟨V', hV', e'⟩ := exists_page_closedBraid_iso r h hV
  obtain ⟨s, hs'⟩ := hV'.2.2.1
  have hq : HasShiftedQuotientDegrees V' s :=
    ⟨hasLattice_toWeilRational (fun _ ↦ id) hs'.1,
      fun v ↦ hasLattice_toWeilRational (fun _ ↦ id) (hs'.2 v)⟩
  exact ⟨(e' 2 one_le_two j a l).some ≪≫ (hp V' s hq 2 one_le_two j a l).some ≪≫
    (this.2 W₀ hW₀ j a l).some⟩

end FurtherNotions.WebsterWilliamson
