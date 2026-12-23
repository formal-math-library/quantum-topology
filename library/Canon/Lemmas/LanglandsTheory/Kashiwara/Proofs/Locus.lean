import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.PointStep
import Canon.Lemmas.DerivedGeometry.IndProper.LocusTorsion
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.MarkedDescent.Proofs.PointwiseLeftAdjoint
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Kashiwara's theorem on a closed locus of a de Rham prestack

Let `S` and `O` be cut out in a prestack in groupoids `W`.  Over every prestack with a map to
`W_dR`, restriction of sheaves to the part over `S` has a fully faithful left adjoint whose
essential image consists of the sheaves with zero values over `O`, and the inclusion of the part
of `W_dR` over `S` is universally left adjointable.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 2.5.6.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.exists_isLeftAdjoint_restriction`: sections;
* `LanglandsTheory.Kashiwara.CutOut.exists_isLeftAdjoint_locus`: sheaves on the locus;
* `LanglandsTheory.Kashiwara.CutOut.isUniversallyLeftAdjointable_locus`: the inclusion.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat InfinityCat.MarkedPair CommDGAlgCat

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack DerivedGeometry.ClosedSupport MappingFamily

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}

/-- The part of `W_dR` over a cut-out locus. -/
abbrev CutOut.locus (h : CutOut W S O) : Prestack k :=
  subprestack _ h.deRhamSet_closed

/-- The inclusion of the part of `W_dR` over a cut-out locus. -/
abbrev CutOut.locusMap (h : CutOut W S O) : h.locus ⟶ ClassicalPrestack.deRham W :=
  subprestackMap _ h.deRhamSet_closed

/-- **Restriction of sections to a cut-out locus has a fully faithful left adjoint onto the
sections with zero values on the complementary one.** -/
theorem CutOut.exists_isLeftAdjoint_restriction (h : CutOut W S O) {Y : Prestack k}
    (t : Y ⟶ ClassicalPrestack.deRham W) :
    ∃ L : sectionsOver (moduleOneProj k) ((InfinityCat.fullSubcomplex _
          (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S))).ι ≫ dgPoints.algebra Y) ⟶
        sectionsOver (moduleOneProj k) (dgPoints.algebra Y),
      IsLeftAdjoint L (restriction (moduleOneProj k) (InfinityCat.fullSubcomplex _
          (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S))).ι rfl) ∧
        InfinityCat.IsFullyFaithful L ∧ essentialImage L = InfinityCat.fullSubcomplex _
          (zeroSections ((Hom.points t).app _ ⁻¹' deRhamSet W O)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  let K : SSet.{u + 1} := dgPoints Y
  let v : K ⟶ DGAlgebra k := dgPoints.algebra Y
  have hv : SSet.leftFibrations v :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_dgPoints Y) Y.2
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  let A : Set (K _⦋0⦌) := dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S)
  let U : Set (K _⦋0⦌) := dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O)
  choose r c hc using h.exists_equations t
  have hA : ∀ (x y : K _⦋0⦌) (g : SSet.Edge x y)
      (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : (algebraOf (v.app _ x)).1 ⟶ R.1),
      v.app _ g.edge = (algebraEdge φ).edge →
        (y ∈ A ↔ ∀ a, IsNilpotent
          (CommDGAlgCat.toZeroHomology R.1 (zeroCyclesMap φ (c x a)))) := fun x y g R φ hg =>
    (hc x y g).1.trans
      (edgeAlgebraMap_condition_iff (fun _ f => ∀ a, IsNilpotent (f a)) (g.map v) φ hg (c x))
  have hAclosed : ∀ a b : K _⦋0⦌, SSet.Edge a b → a ∈ A → b ∈ A := fun a b g ha =>
    h.deRhamSet_closed _ _ ((g.map ((dgPoints Y).ι ≫ fst _ _)).map (Hom.points t)) ha
  have hAP : ∀ y ∈ A, ∀ p : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌,
      p.1 ∈ vanishingValues (moduleOneProj k) v U y := fun y hy p => by
    have hR : v.app _ y = algebraVertex (algebraOf (v.app _ y)) :=
      CoherentNerve.eq_vertexOf_obj _
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (((SSet.Edge.id y).map v).ofEq hR hR)
    exact mem_vanishingValues_of_isNilpotent
      (openEquations_of_edge (openEquations_of_edgeAlgebraMap fun y' g => (hc y y' g).2) hv
        (SSet.Edge.id y) hφ.symm) hR hv ((hA y y _ _ φ hφ.symm).1 hy) p
  have hext := fun x => extend_and_fullyFaithfulOut_point K v hv A U hAclosed hAP x
    (algebraOf (v.app _ x))
    (CoherentNerve.eq_vertexOf_obj _) (r x) (c x) (hA x)
    (openEquations_of_edgeAlgebraMap fun y g => (hc x y g).2)
  obtain ⟨L, hadj, hff, himg⟩ := exists_isLeftAdjoint_restriction_of_forall_slice hq
    (vanishingValues_coCartesian (v := v) (U := U) hq) (InfinityCat.fullSubcomplex K A)
    (fun x => (hext x).1) (fun x => (hext x).2)
  refine ⟨L, hadj, hff, himg.trans (congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun s => ?_))⟩
  refine (mem_valuesIn_vanishingValues_iff hq s).trans (forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [InfinityCat.MarkedPair.value_app_eq]

/-- **Kashiwara's theorem.**  Pullback of sheaves to the part over a cut-out locus has a fully
faithful left adjoint, with essential image the sheaves with zero values over the complementary
locus. -/
theorem CutOut.exists_isLeftAdjoint_locus (h : CutOut W S O) :
    ∃ L : (QCoh h.locus : SSet.{u + 1}) ⟶ QCoh (ClassicalPrestack.deRham W),
      IsLeftAdjoint L (underlyingPullback h.locusMap) ∧ InfinityCat.IsFullyFaithful L ∧
        ∀ N : (QCoh (ClassicalPrestack.deRham W) : SSet.{u + 1}) _⦋0⦌,
          N ∈ (essentialImage L).obj (op ⦋0⦌) ↔
            (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) _).inv.app _ N ∈
              zeroSections (deRhamSet W O) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction (𝟙 (ClassicalPrestack.deRham W))
  exact exists_isLeftAdjoint_underlyingPullback_subprestack h.deRhamSet_closed
    (isCoCartesianFibration_moduleFamilyProj k) (deRhamSet W O) (𝟙 _) hL hff himg

/-- **The inclusion of a cut-out locus is universally left adjointable.** -/
theorem CutOut.isUniversallyLeftAdjointable_locus (h : CutOut W S O) :
    IsUniversallyLeftAdjointable h.locusMap := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t
  refine hasKeptUniversalArrows_of_torsion _ (ZeroValuesOn hM (deRhamSet W O))
    (zeroValuesOn_pullback hM _) t (fun M => ?_) fun A' t' N hN V => ?_
  · obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction t
    exact exists_zeroValuesOn_pullback_iso h.deRhamSet_closed hM _ t hL hff himg M
  · obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction t'
    exact bijective_map_of_zeroValuesOn h.deRhamSet_closed hM _ t' hL hff himg N hN V

end LanglandsTheory.Kashiwara
