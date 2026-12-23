import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Untwist
import Canon.Lemmas.LanglandsTheory.UnitSection.LocusEquivalence
import Canon.Lemmas.LanglandsTheory.UnitSection.NegationLoops
import Canon.Lemmas.LanglandsTheory.UnitSection.Proofs.Detection

/-!
# Half-twisted crystals on the unit locus are crystals on tuples

Pullback to the gerbe of roots of the trivial line identifies the crystals on the sub-prestack of
the unit locus with those on the gerbe, and pullback along the unit section identifies the
half-twisted ones with the crystals on tuples of points.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitSection.isEquivalence_dmodPullback_gerbeToLocus`
* `LanglandsTheory.UnitSection.isEquivalence_ι_comp_hoPullback_unitSectionToLocus`: **untwisting**
  on the unit locus.
* `LanglandsTheory.UnitSection.isHalfTwistedOnLocus_grassmannianRestriction`: sheaves half-twisted on
  the local Hecke space restrict to crystals it applies to.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  HopfAlgebra DerivedGeometry DerivedGeometry.ClassicalPrestack Simplicial Opposite SSet

namespace LanglandsTheory.UnitSection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- **Pullback from the unit locus to the gerbe of roots is an equivalence.** -/
theorem isEquivalence_dmodPullback_gerbeToLocus :
    InfinityCat.IsEquivalence (dmodPullback (gerbeToLocus (X := X) (n := n) hH)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact isEquivalence_pullback_deRhamMap _ fun R _ =>
    isEquivalence_inducedFunctor_gerbeToLocus hH R

omit [IsAlgClosed k] [CharZero k] in
/-- Functors into a full subcategory with equal composites into the category are equal. -/
theorem eq_of_comp_ι {C : Type*} [Category* C] {D : Type*} [Category* D] {P : ObjectProperty D}
    {F G : C ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  have key : ∀ {A A' B B' : P.FullSubcategory}, A = A' → B = B' →
      ∀ {φ : A ⟶ B} {ψ : A' ⟶ B'}, HEq φ.hom ψ.hom → HEq φ ψ := by
    rintro A _ B _ rfl rfl φ ψ h
    exact heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq h))
  have hobj : ∀ a, F.obj a = G.obj a := fun a =>
    ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj h a)
  exact CategoryTheory.Functor.hext hobj fun a b f =>
    key (hobj a) (hobj b) (CategoryTheory.Functor.hcongr_hom h f)

/-- The unit section into the unit locus is the section of the trivialisation into it. -/
theorem dmodPullback_unitSectionToLocus :
    dmodPullback (unitSectionToLocus (X := X) (n := n) hH) =
      dmodPullback ((sqrtSection (selfTrivialisation
        (pointsStack X (ULift.{u} (Fin (n + 1)))))).comp (gerbeToLocus hH)) :=
  congrArg Prestack.underlyingPullback (deRhamMap_eq_of_toFunctor_eq
    (eq_of_comp_ι (sqrtSection_comp_gerbeToGrassmannian hH).symm))

/-- The crystals on a gerbe of square roots isomorphic to half-twisted ones. -/
abbrev halfTwistedClasses {Z : ClassicalPrestack k} (L : StackLine Z) :
    ObjectProperty (hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) :=
  fun Y => ∃ F ∈ (halfTwisted L).obj (op ⦋0⦌), Nonempty (SSet.hoObj F ≅ Y)

omit [IsAlgClosed k] in
/-- Pullback along the section is an equivalence from the crystals of the gerbe negated by `-1`. -/
theorem isEquivalence_ι_comp_sqrtSection {Z : ClassicalPrestack k} {L : StackLine Z}
    (e : StackLine.Iso (StackLine.trivial Z) L) :
    ((halfTwistedClasses L).ι ⋙ hoPullback (sqrtSection e)).IsEquivalence := by
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) := InfinityCat.quasicategory_fullSubcomplex _
  let Q := halfTwistedClasses L
  let I := (hoFunctor.map (halfTwisted L).ι).toFunctor
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  have hI : ∀ a, Q (I.obj a) := fun a => by
    obtain ⟨⟨⟨F, hF⟩⟩⟩ := a
    exact ⟨F, hF, ⟨Iso.refl _⟩⟩
  let J := Q.lift I hI
  have : J.EssSurj := ⟨fun ⟨Y, F, hF, ⟨i⟩⟩ =>
    ⟨Truncated.HomotopyCategory.mk (V := (truncation 2).obj (halfTwisted L : SSet.{u + 1}))
      ⟨F, hF⟩, ⟨Q.fullyFaithfulι.preimageIso i⟩⟩⟩
  have : J.IsEquivalence := { }
  have hIS : (hoFunctor.map ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e))).toFunctor =
      J ⋙ Q.ι ⋙ hoPullback (sqrtSection e) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have : (J ⋙ Q.ι ⋙ hoPullback (sqrtSection e)).IsEquivalence :=
    hIS ▸ isEquivalence_hoFunctor_map (isEquivalence_halfTwisted_sqrtSection e)
  exact CategoryTheory.Functor.isEquivalence_of_comp_left J _

/-- The crystals on the sub-prestack of the unit locus isomorphic to half-twisted ones. -/
abbrev isHalfTwistedOnLocus :
    ObjectProperty (hoFunctor.obj (Prestack.QCoh (locusPrestack k H X n).deRham : SSet.{u + 1})) :=
  (halfTwistedClasses (StackLine.trivial (pointsStack X (ULift.{u} (Fin (n + 1)))))).inverseImage
    (hoPullback (gerbeToLocus hH))

/-- **Pullback along the unit section is an equivalence on half-twisted crystals on the unit
locus.** -/
theorem isEquivalence_ι_comp_hoPullback_unitSectionToLocus :
    ((isHalfTwistedOnLocus hH).ι ⋙
      hoPullback (unitSectionToLocus (X := X) (n := n) hH)).IsEquivalence := by
  let L := StackLine.trivial (pointsStack X (ULift.{u} (Fin (n + 1))))
  let e := selfTrivialisation (pointsStack X (ULift.{u} (Fin (n + 1))))
  let Q := halfTwistedClasses L
  have hQ : Q.IsClosedUnderIsomorphisms := ⟨fun i ⟨F, hF, ⟨j⟩⟩ => ⟨F, hF, ⟨j ≪≫ i⟩⟩⟩
  let E := hoPullback (gerbeToLocus (X := X) (n := n) hH)
  have : E.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_gerbeToLocus hH)
  let T := Q.lift ((Q.inverseImage E).ι ⋙ E) fun Y => Y.property
  have : T.EssSurj := ⟨fun ⟨Y, hY⟩ =>
    ⟨⟨E.objPreimage Y, Q.prop_of_iso (E.objObjPreimageIso Y).symm hY⟩,
      ⟨Q.fullyFaithfulι.preimageIso (E.objObjPreimageIso Y)⟩⟩⟩
  have : T.Full := ⟨fun {a b} f =>
    ⟨(Q.inverseImage E).homMk (E.preimage f.hom), ObjectProperty.hom_ext _ (E.map_preimage _)⟩⟩
  have : T.Faithful := ⟨fun {a b f g} h =>
    ObjectProperty.hom_ext _ (E.map_injective (congrArg (fun φ => φ.hom) h))⟩
  have : T.IsEquivalence := { }
  have : (Q.ι ⋙ hoPullback (sqrtSection e)).IsEquivalence := isEquivalence_ι_comp_sqrtSection e
  have hU : hoPullback (unitSectionToLocus (X := X) (n := n) hH) =
      E ⋙ hoPullback (sqrtSection e) :=
    (congrArg (fun f => (hoFunctor.map f).toFunctor) (dmodPullback_unitSectionToLocus hH)).trans
      (hoPullback_comp _ _).symm
  rw [hU]
  exact inferInstanceAs (T ⋙ Q.ι ⋙ hoPullback (sqrtSection e)).IsEquivalence

/-- **A half-twisted sheaf restricts to a half-twisted crystal on the unit locus.** -/
theorem isHalfTwistedOnLocus_grassmannianRestriction (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (h : IsHalfTwisted M) :
    isHalfTwistedOnLocus hH ((hoPullback (restrictPointsι (grassmannianGerbe k H X n)
      (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n)) Kashiwara.locusPoints_of_hom)).obj
        (SSet.hoObj (grassmannianRestriction M hM))) :=
  ⟨_, mem_halfTwisted_gerbeToGrassmannian hH M hM h,
    ⟨eqToIso (CategoryTheory.Functor.congr_obj (hoPullback_comp (gerbeToLocus hH)
      (restrictPointsι (grassmannianGerbe k H X n)
        (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n)) Kashiwara.locusPoints_of_hom))
      (SSet.hoObj (grassmannianRestriction M hM))).symm⟩⟩

end LanglandsTheory.UnitSection

end
