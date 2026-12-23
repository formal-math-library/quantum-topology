import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartOrthogonal
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CoconnectiveFieldValues
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitFieldValues
import Canon.Lemmas.LanglandsTheory.UnitSection.LocusDimension
import Canon.Lemmas.LanglandsTheory.UnitSection.Proofs.Untwist
import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.ConnectiveSupport
import Canon.Lemmas.LanglandsTheory.UnitSection.Proofs.Determined

/-!
# The pullback along the unit section is connective at charts

A crystal on the Grassmannian of one point that vanishes off the unit locus, and whose pullback
along the unit section has no homology in degrees at least zero at the smooth charts of the curve,
is perverse coconnective: the models in the unit locus have dimension at most one.  A perverse
half-twisted sheaf that vanishes off the unit locus has no maps to these after the shift, and by
untwisting and Kashiwara's theorem every crystal on the curve is such a pullback: so its pullback
is connective at the charts.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main results

* `LanglandsTheory.mem_perverseCoconnective_of_unitSection`: the coconnective extensions;
* `LanglandsTheory.isConnectiveAt_unitCrystal`: connectivity of the pullback at charts.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement AlgebraicGeometry
open DerivedGeometry.ClassicalPrestack (classicalPointAt)

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

/-- The pullback of a crystal on the Grassmannian to the curve along the unit section. -/
abbrev curveRestriction
    (N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.QCoh (CrystalPoint.schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (ClassicalPrestack.deRhamMap
    (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app _
    ((underlyingPullback (ClassicalPrestack.deRhamMap
      (UnitSection.unitSection hH (n := 0)))).app _ N)

/-- **Crystals on the Grassmannian that vanish off the unit locus and are strictly coconnective at
the charts of the curve along the unit section are perverse coconnective.** -/
theorem mem_perverseCoconnective_of_unitSection
    (N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌)
    (hoff : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ N y).obj a).toDGModule.HomologyVanishes d)
    (hC : ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
      ∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple (CrystalPoint.schemePrestack X).deRham
        (curveRestriction hH N)
        (CrystalPoint.dgPoint ((CrystalPoint.ofReductionPoint X).obj c))).obj
          a).toDGModule.HomologyVanishes n) :
    N ∈ perverseCoconnective (grassmannianGerbe k H X 0) := by
  let W := grassmannianGerbe k H X 0
  have hcut := UnitLocus.cutOut_unitLocus k H X 0
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected X.hom
  intro d z hz n hn
  refine valueVanishes_of_models N 0 (fun a ha hft hfin e he R hR y hy φ hφ j hj => ?_) hz
    (by simp only [excludedDegrees, Set.mem_ofPred_eq] at hn; omega)
  let b := classicalPointAt y
  have hb : IsField (W.p.obj b) := isField_classicalPointAt hR hy
  rcases hcut.mem_or_mem_of_isField_obj hb with hbS | hbO
  swap
  · exact hoff y hbO j
  have haS : a ∈ UnitLocus.unitLocus k H X 0 := by
    let _ := hb.toField
    obtain ⟨t, ht⟩ := hcut a inferInstance
    refine (ht a (𝟙 a) inferInstance).1.2 fun x hx => ?_
    have h0 := (ht b φ inferInstance).1.1 hbS x hx
    have hx0 := hφ (h0.trans (map_zero (W.p.map φ).hom).symm)
    rw [hx0, map_zero]
  have he1 := UnitSection.ringKrullDim_le_one_of_mem_unitLocus hH haS hfin he
  have hsub : Subsingleton (FactorisationOperation.Label b.obj.point.chain.operation) := by
    rw [b.obj.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨i⟩ : Nonempty (FactorisationOperation.Label b.obj.point.chain.operation) := by
    rw [b.obj.operation_eq]
    exact ⟨(0 : Fin 1)⟩
  have hA : IsField b.obj.point.chain.algebra := hb
  let _ : Field b.obj.point.chain.algebra := hA.toField
  let Ω := AlgebraicClosure b.obj.point.chain.algebra
  let L := CommAlgCat.of k Ω
  let P := (resolvedReduction k).obj L
  let ρ : L ≅ P :=
    (CommAlgCat.isoMk (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero Ω)).trans
      (AlgEquiv.quotientBot k Ω)).symm) :
        _ ≅ (CommAlgCat.nilradicalReduction k).obj L) ≪≫ ((resolvedReductionIso k).app L).symm
  let g : b.obj.point.chain.algebra ⟶ P :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k b.obj.point.chain.algebra Ω) ≫ ρ.hom
  let q : testScheme P ⟶ X := testHom g ≫ b.obj.point.chain.points i
  let w : CrystalPoint (CrystalPoint.schemePrestack X) := ⟨L, ⟨P, q⟩, rfl⟩
  have hw : IsField w.alg := Field.toIsField Ω
  let Q := unitCrystalPoint (H := H) hH w
  have : IsLocalRing Q.pt.obj.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso ρ).toRingEquiv.isLocalRing
  have hsq : ∀ c : P, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self
      ((CommAlgCat.algEquivOfIso ρ).symm c : Ω)
    exact ⟨CommAlgCat.algEquivOfIso ρ r, (CommAlgCat.algEquivOfIso ρ).symm.injective
      (by rw [map_mul, AlgEquiv.symm_apply_apply, hr])⟩
  obtain ⟨m, -⟩ := Grassmannian.exists_hom_of_isTrivialModification hH (A := b.obj)
    (B := Q.pt.obj) hbS (UnitSection.unitSection_mem_unitLocus hH _) hsq g
    fun _ => congrArg (fun l => testHom g ≫ b.obj.point.chain.points l) (Subsingleton.elim i _)
  refine (forall_homologyVanishes_iff_of_classicalHom N hR
    (CrystalPoint.isFieldAlgebra_resolvedObj Q hw) hy (CrystalPoint.algebra_dgPoint Q)
    ((ObjectProperty.homMk m : b ⟶ Q.pt) ≫ eqToHom (CrystalPoint.classicalPointAt_dgPoint Q).symm)
    j).2 ?_
  suffices h : ∀ a, ((valueTuple (CrystalPoint.schemePrestack X).deRham (curveRestriction hH N)
      (CrystalPoint.dgPoint w)).obj a).toDGModule.HomologyVanishes j by
    rwa [show valueTuple _ (curveRestriction hH N) (CrystalPoint.dgPoint w) =
      valueTuple _ N (CrystalPoint.dgPoint Q) from
        (CrystalPoint.valueTuple_pullback_deRhamMap _ _ w).trans
          (CrystalPoint.valueTuple_pullback_deRhamMap _ _ _)] at h
  by_cases hj0 : 0 < j
  · exact CrystalPoint.homologyVanishes_of_coconnective_charts hC w hw hj0
  refine CrystalPoint.homologyVanishes_of_coconnective_charts_of_not_constant hC w hw
    (fun x hx => ?_) (by omega)
  have hat : RootedGrassmannianPoint.IsAt x b := fun l => by
    rw [Subsingleton.elim l i]
    have : Nontrivial P := (CommAlgCat.algEquivOfIso ρ).symm.toEquiv.nontrivial
    refine eq_of_testHom_comp_eq hb g (hx.trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ x) (PuncturedDiscData.testHom_comp
      (CommAlgCat.ofHom (Algebra.ofId k b.obj.point.chain.algebra)) g)).trans
        (Category.assoc _ _ _))
    exact congrArg (fun f : CommAlgCat.of k k ⟶ P => testHom f ≫ x)
      (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  have h0 := he.symm.trans (UnitSection.ringKrullDim_eq_zero_of_mem_unitLocus hH haS hfin
    (UnitSection.isAt_of_injective φ hφ hat))
  have : e = 0 := by exact_mod_cast h0
  omega

variable (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- A perverse sheaf on the Grassmannian has no maps to a perverse coconnective crystal. -/
theorem subsingleton_hom_of_isShiftedPerverse (hperv : IsShiftedPerverse M hM)
    {N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : N ∈ perverseCoconnective (grassmannianGerbe k H X 0)) :
    Subsingleton (hoObj (grassmannianRestriction M hM) ⟶ hoObj N) := by
  obtain ⟨M₁, ⟨c, hs, ⟨e⟩⟩, hM₁, -⟩ := hperv
  have hC := isStableCategory_qcoh (grassmannianGerbe k H X 0).deRham
  have := hC.quasicategory
  let := suspensionHasShift hC
  obtain ⟨N', hN'⟩ := exists_isSuspension_to hC N
  have := hM₁ N hN N' hN'
  obtain ⟨e₁⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hs
  obtain ⟨e₂⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hN'
  refine ⟨fun f g => (cancel_epi (e₁ ≪≫ e).hom).1 ((cancel_mono e₂.inv).1 ?_)⟩
  obtain ⟨f', hf'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective
    (((e₁ ≪≫ e).hom ≫ f) ≫ e₂.inv)
  obtain ⟨g', hg'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective
    (((e₁ ≪≫ e).hom ≫ g) ≫ e₂.inv)
  rw [← hf', ← hg', Subsingleton.elim f' g']

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Pullbacks along the constant tuple and the point of a tuple are inverse. -/
theorem hoPullback_constantTuple_comp_tuplePoint :
    hoPullback (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))) ⋙
        hoPullback (CrystalPoint.tuplePoint X (ULift.{u} (Fin 1))) = 𝟭 _ ∧
      hoPullback (CrystalPoint.tuplePoint X (ULift.{u} (Fin 1))) ⋙
        hoPullback (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))) = 𝟭 _ := by
  refine ⟨(hoPullback_comp _ _).trans (hoPullback_eq_id ?_),
    (hoPullback_comp _ _).trans (hoPullback_eq_id ?_)⟩
  · exact congrArg (fun α => (ClassicalPrestack.ofFunctorMap α).toFunctor)
      (CrystalPoint.tuplePointHom_comp_constantTupleHom X (ULift.{u} (Fin 1)))
  · exact congrArg (fun α => (ClassicalPrestack.ofFunctorMap α).toFunctor)
      (show CrystalPoint.constantTupleHom X (ULift.{u} (Fin 1)) ≫
        CrystalPoint.tuplePointHom X (ULift.{u} (Fin 1)) = 𝟙 _ from rfl)

include hH in
/-- **Untwisting and Kashiwara's theorem along the unit section**: every crystal on the curve is
the pullback of one on the Grassmannian that vanishes off the unit locus, with no more maps from a
half-twisted sheaf that vanishes there. -/
theorem exists_extension_of_curve (htw : IsHalfTwisted M)
    (hoff : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ (grassmannianRestriction M hM) y).obj a
        ).toDGModule.HomologyVanishes d)
    (C : (Prestack.QCoh (CrystalPoint.schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ N : (Prestack.QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌,
      (∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
        ∀ (d : ℤ) a, ((valueTuple _ N y).obj a).toDGModule.HomologyVanishes d) ∧
      Nonempty (hoObj (curveRestriction hH N) ≅ hoObj C) ∧
      (Subsingleton (hoObj (grassmannianRestriction M hM) ⟶ hoObj N) →
        Subsingleton (hoObj (curveRestriction hH (grassmannianRestriction M hM)) ⟶ hoObj C)) := by
  let W := grassmannianGerbe k H X 0
  let K := CrystalPoint.constantTuple X (ULift.{u} (Fin 1))
  let K' := CrystalPoint.tuplePoint X (ULift.{u} (Fin 1))
  let Z := StackLine.trivial (pointsStack X (ULift.{u} (Fin 1)))
  let G := UnitSection.gerbeToGrassmannian (X := X) (n := 0) hH
  let s := sqrtSection (UnitSection.selfTrivialisation (pointsStack X (ULift.{u} (Fin 1))))
  let R := grassmannianRestriction M hM
  have := (isStableCategory_qcoh W.deRham).quasicategory
  have := (isStableCategory_qcoh (squareRootGerbe Z).deRham).quasicategory
  have hσ : hoPullback (UnitSection.unitSection (X := X) (n := 0) hH) =
      hoPullback G ⋙ hoPullback s :=
    (congrArg (fun f => (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor)
      (deRhamMap_eq_of_toFunctor_eq
        (UnitSection.sqrtSection_comp_gerbeToGrassmannian hH).symm)).trans
      (hoPullback_comp _ _).symm
  let Qt := UnitSection.halfTwistedClasses Z
  have hEs : (Qt.ι ⋙ hoPullback s).IsEquivalence := UnitSection.isEquivalence_ι_comp_sqrtSection _
  obtain ⟨hK, hK'⟩ := hoPullback_constantTuple_comp_tuplePoint (X := X)
  have : (hoPullback K).IsEquivalence := (CategoryTheory.Equivalence.mk (hoPullback K)
    (hoPullback K') (eqToIso hK.symm) (eqToIso hK')).isEquivalence_functor
  let E := (Qt.ι ⋙ hoPullback s) ⋙ hoPullback K
  have hE : E.IsEquivalence := inferInstance
  let A₁ := E.objPreimage (hoObj C)
  obtain ⟨L, hL, hLff, himg⟩ :=
    (UnitLocus.cutOut_unitLocus k H X 0).exists_isLeftAdjoint_dmodPullback
      G (fun P _ => UnitSection.gerbeToGrassmannian_mem_unitLocus hH P)
      (fun P P' _ => UnitSection.bijective_map_gerbeToGrassmannian hH P P')
      (fun b hb _ =>
        let ⟨P, ⟨f⟩⟩ := UnitSection.exists_gerbePoint_hom hH b.obj hb
        ⟨P, ⟨ObjectProperty.homMk f⟩⟩)
  obtain ⟨N, hN, ⟨η⟩⟩ := hL.exists_app_iso hLff A₁.obj.as.as
  have hR₀ : R ∈ (essentialImage L).obj (op ⦋0⦌) :=
    (himg R).2 (Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes R hoff)
  have hpush : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (x : A _⦋0⦌),
      (hoFunctor.map f).toFunctor.obj (hoObj x) = hoObj (f.app _ x) := fun _ _ => rfl
  have hobj : ∀ V, hoObj (curveRestriction hH V) =
      (hoPullback K).obj ((hoPullback s).obj ((hoPullback G).obj (hoObj V))) := fun V => by
    refine (hpush (ClassicalPrestack.dmodPullback K) _).symm.trans (congrArg (hoPullback K).obj ?_)
    exact (hpush (ClassicalPrestack.dmodPullback (UnitSection.unitSection hH)) V).symm.trans
      (CategoryTheory.Functor.congr_obj hσ (hoObj V))
  have hroundtrip : ∀ {A : SSet.{u + 1}} (x : hoFunctor.obj A), hoObj x.as.as = x := fun _ => rfl
  let η' : (hoPullback G).obj (hoObj N) ≅ A₁.obj :=
    eqToIso (hpush (ClassicalPrestack.dmodPullback G) N) ≪≫ η ≪≫ eqToIso (hroundtrip A₁.obj)
  let α : (hoPullback K).obj ((hoPullback s).obj ((hoPullback G).obj (hoObj N))) ≅ hoObj C :=
    (hoPullback K).mapIso ((hoPullback s).mapIso η') ≪≫ E.objObjPreimageIso (hoObj C)
  refine ⟨N, ?_, ?_, ?_⟩
  · intro y hy d
    have hmem := (himg N).1 hN
    simp only [Kashiwara.zeroCrystals, Set.mem_ofPred_eq] at hmem
    have hyy : y ∈ dgPointsIn (Y := (grassmannianGerbe k H X 0).deRham)
        (Kashiwara.deRhamSet (grassmannianGerbe k H X 0)
          (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0))) := hy
    exact homologyVanishes_of_mem_zeroSections hmem hyy d
  · exact ⟨eqToIso (hobj N) ≪≫ α⟩
  intro hsub
  refine ⟨fun f g => ?_⟩
  let rA : Qt.FullSubcategory := ⟨(hoPullback G).obj (hoObj R), _,
    UnitSection.mem_halfTwisted_gerbeToGrassmannian hH M hM htw, ⟨Iso.refl _⟩⟩
  let nA : Qt.FullSubcategory := ⟨(hoPullback G).obj (hoObj N),
    A₁.property.imp fun F hF => ⟨hF.1, hF.2.map (· ≪≫ η'.symm)⟩⟩
  have hbij := hL.bijective_map_of_mem_essentialImage hLff hR₀ (hoObj N)
  obtain ⟨f₁, hf₁⟩ := E.map_surjective (X := rA) (Y := nA)
    (eqToHom (hobj R).symm ≫ f ≫ α.inv)
  obtain ⟨g₁, hg₁⟩ := E.map_surjective (X := rA) (Y := nA)
    (eqToHom (hobj R).symm ≫ g ≫ α.inv)
  obtain ⟨f₂, hf₂⟩ := hbij.2 f₁.hom
  obtain ⟨g₂, hg₂⟩ := hbij.2 g₁.hom
  have h1 : f₁ = g₁ := ObjectProperty.hom_ext _
    (hf₂.symm.trans ((congrArg _ (@Subsingleton.elim _ hsub f₂ g₂)).trans hg₂))
  exact (cancel_mono α.inv).1 ((cancel_epi (eqToHom (hobj R).symm)).1
    (hf₁.symm.trans ((congrArg E.map h1).trans hg₁)))

include hH in
/-- **The pullback along the unit section of a perverse half-twisted sheaf that vanishes off the
unit locus is connective at the charts of the curve.** -/
theorem isConnectiveAt_unitCrystal (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hperv : IsShiftedPerverse M hM) (htw : IsHalfTwisted M)
    (hoff : ∀ y, classicalPointAt y ∈ Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ (grassmannianRestriction M hM) y).obj a
        ).toDGModule.HomologyVanishes d)
    {c : ReductionPoint X} (hs : Algebra.Smooth k c.1.obj) (ho : IsOpenImmersion c.2.left) :
    CrystalPoint.IsConnectiveAt (unitCrystal hH M hM)
      ((CrystalPoint.mapPoints (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj
        ((CrystalPoint.ofReductionPoint X).obj c)) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  let Xs : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨X, ‹Smooth X.hom›, inferInstance, inferInstance⟩
  have hconn : CrystalPoint.IsConnectiveAt (curveRestriction hH (grassmannianRestriction M hM))
      ((CrystalPoint.ofReductionPoint X).obj c) := by
    refine CrystalPoint.isConnectiveAt_of_leftOrthogonal_charts Xs hT _ (fun C hC => ?_) hs ho
    obtain ⟨N, hNoff, ⟨β⟩, hsub⟩ := exists_extension_of_curve hH M hM htw hoff C
    refine hsub (subsingleton_hom_of_isShiftedPerverse M hM hperv
      (mem_perverseCoconnective_of_unitSection hH N hNoff fun z hzs hzo a n hn => ?_))
    exact (forall_homologyVanishes_iff_of_iso (CrystalPoint.algebra_dgPoint _)
      ((SSet.hoFunctor.map (pointValue (CrystalPoint.algebra_dgPoint _))).toFunctor.mapIso β)
      n).2 (fun a => hC z hzs hzo a n hn) a
  intro a n hn
  have h : ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple (CrystalPoint.schemePrestack X).deRham
      (curveRestriction hH (grassmannianRestriction M hM))
      (CrystalPoint.dgPoint ((CrystalPoint.ofReductionPoint X).obj c))).obj
        a).toDGModule.HomologyVanishes n := hconn
  revert a
  rw [show valueTuple _ (unitCrystal hH M hM) (CrystalPoint.dgPoint ((CrystalPoint.mapPoints
      (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj
        ((CrystalPoint.ofReductionPoint X).obj c))) = _ from
    (CrystalPoint.valueTuple_pullback_deRhamMap _ (unitCrystal hH M hM) _).symm]
  exact fun a => h a n hn

end LanglandsTheory

end
