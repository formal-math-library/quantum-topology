import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.LanglandsTheory.HalfTwist.HeckeWitness
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SingleBundle
import Canon.Lemmas.LanglandsStatement.GlobalTupleExamples
import Canon.Lemmas.SatakeTheory.GlobalPoints

/-!
# A half-twisted crystal on bundles with a non-zero value

For a trivialised line on bundles there is a half-twisted crystal whose value at a bundle with the
unit root has homology.  So the sheaf of the automorphic family that it gives over the module
without labels is not zero.

## Main results

* `LanglandsTheory.exists_halfTwisted_not_isZeroInDegree`: the crystal.
* `LanglandsTheory.exists_fromBunSheaves_not_isZeroInDegree`: the sheaf of the family.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open CategoryTheory.DiscretePresheaf (exists_pullback_vertex)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- The module of a sheaf at a dg point is its evaluation there. -/
theorem sectionMap_app_eq_underlyingEvaluation {W : Prestack k}
    (F : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌)
    (z : (Prestack.dgPoints W : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.sectionMap W F).app _ z = ((Prestack.underlyingEvaluation W z).app _ F).1.1 := by
  rw [Prestack.sectionMap_eq_qcohFamily]
  refine Eq.trans ?_ (Prestack.sectionValue_eq_underlyingEvaluation F z)
  exact congrArg ((Prestack.qcohFamily W).app _) (Prod.ext rfl (InfinityCat.const_app_zero F z))

/-- Equivalent sheaves have homology in the same degrees. -/
theorem isZeroInDegree_of_isInvertibleEdge {W : Prestack k}
    {F G : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌} (r : Edge F G)
    (hr : (Prestack.QCoh W : SSet.{u + 1}).IsInvertibleEdge r.edge)
    (z : (Prestack.dgPoints W : SSet.{u + 1}) _⦋0⦌) {n : ℤ}
    (h : IsZeroInDegree ((Prestack.sectionMap W F).app _ z) n) :
    IsZeroInDegree ((Prestack.sectionMap W G).app _ z) n := by
  obtain ⟨e⟩ : Nonempty (SSet.hoObj F ≅ SSet.hoObj G) := by
    obtain ⟨I⟩ := hr
    obtain ⟨e, rfl, rfl⟩ := r
    exact ⟨@asIso _ _ _ _ _ (isIso_homMk_of_invStruct I)⟩
  rw [sectionMap_app_eq_underlyingEvaluation] at h ⊢
  exact forall_tupleOf_of_retract (Retract.map ⟨e.inv, e.hom, e.inv_hom_id⟩
    (SSet.hoFunctor.map (Prestack.underlyingEvaluation W z)).toFunctor)
    (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg) h

/-- **A half-twisted crystal with homology** at the points with the unit root. -/
theorem exists_halfTwisted_not_isZeroInDegree {Y : ClassicalPrestack k} {L : StackLine Y}
    (e : StackLine.Iso (StackLine.trivial Y) L) :
    ∃ F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌,
      ∀ z : (Prestack.dgPoints (signedPoints Y).deRham : SSet.{u + 1}) _⦋0⦌,
        (Prestack.dgPoints.algebra _).app _ z = algebraVertex (groundSemifree k) →
          ¬ IsZeroInDegree ((Prestack.sectionMap (squareRootGerbe L).deRham F.1).app _
            ((Prestack.dgPointsMap (deRhamMap (signedToGerbe e))).app _ z)) 0 := by
  obtain ⟨F, G, r, hF, hr, hG⟩ := exists_halfTwisted_signedSection e
  refine ⟨⟨F, hF⟩, fun z hz h => ?_⟩
  rw [← sectionMap_underlyingPullback_app] at h
  have h' := isZeroInDegree_of_isInvertibleEdge r hr z h
  have hv : (Prestack.sectionMap _ G).app _ z = (groundUnitObject k).1.1 := by
    rw [hG]
    refine (SignTwist.twist_app_zero _ _ _ z).trans ?_
    refine (congrArg ((freeSection fun _ : PUnit.{u + 1} => (0 : ℤ)).app _) hz).trans ?_
    exact (tupleVertex_tupleOf _).symm.trans rfl
  rw [hv] at h'
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    (zeroHomologyGroundEquiv k).toEquiv.nontrivial
  exact not_unit_homologyVanishes (groundSemifree k).1 (h' (0 : Fin 1))

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (e : StackLine.Iso (StackLine.trivial _) L)

/-- The chain of one bundle, with the unit root. -/
def unitRootChain (P : BunPoint X (hopfGroup k H)) : RootedGlobalChain.{u, u + 1} L where
  chain := SingleBundle.chain P
  root c := (sqrtSectionPoint e ((SingleBundle.chain P).cutBundle c.1 c.2)).root
  invertible c := (sqrtSectionPoint e ((SingleBundle.chain P).cutBundle c.1 c.2)).invertible
  square c := (sqrtSectionPoint e ((SingleBundle.chain P).cutBundle c.1 c.2)).square
  square_surjective c :=
    (sqrtSectionPoint e ((SingleBundle.chain P).cutBundle c.1 c.2)).square_surjective

variable (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- A point over the module without labels, over the ground field, with the unit root. -/
theorem exists_unitRootPoint :
    ∃ (w : (partPoints (globalOperations χ hχ)
        (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0)) _⦋0⦌)
      (z : (Prestack.dgPoints (signedPoints (bunStack X (hopfGroup k H))).deRham :
        SSet.{u + 1}) _⦋0⦌),
      (Prestack.dgPoints.algebra _).app _ z = algebraVertex (groundSemifree k) ∧
        (bunIdentityPoint χ hχ).app _
            ((partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0).app _ w) =
          (Prestack.dgPointsMap (deRhamMap (signedToGerbe e))).app _ z := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  let R : (DGAlgebra k) _⦋0⦌ := algebraVertex (groundSemifree k)
  let S : CommAlgCat.{u} k := SatakeTheory.GlobalPoints.reducedComponents R
  let P : BunPoint X (hopfGroup k H) := ⟨S, SchemeTorsor.trivial (hopfGroup k H) _⟩
  let A := unitRootChain e P
  obtain ⟨y, h₁, h₂, h₃⟩ := SatakeTheory.GlobalPoints.exists_dgPoint (χ := χ) (hχ := hχ) R
    (.left A) rfl
  have key : ∀ {A B : SSet.{u + 1}} {y : Δ[0] ⟶ A} {f : A ⟶ B} {a : B _⦋0⦌},
      y ≫ f = SSet.yonedaEquiv.symm a → f.app _ (SSet.yonedaEquiv y) = a := fun h =>
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ h).trans (Equiv.apply_symm_apply _ _))
  let σ := constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0
  obtain ⟨w, h₄, h₅⟩ := exists_pullback_vertex (nerveMap (SubOperation.toOperation σ))
    (globalOperations χ hχ) (ComposableArrows.mk₀ ⟨0, 0, 0, le_rfl, le_rfl, bunPosition.{u}⟩)
    (SSet.yonedaEquiv y) ((ComposableArrows.ext₀ rfl).trans (key h₁).symm)
  have hv : (pullback.snd _ _ : bunIdentityPoints χ hχ ⟶ _).app _
      ((partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0).app _ w) =
        SSet.yonedaEquiv y :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (bunIdentityPoints.toIdentity_snd χ hχ 0) (op ⦋0⦌)) w).trans h₅
  let b := (SingleBundle.chain P).cutBundle (SingleBundle.cut P).1 (SingleBundle.cut P).2
  let C : (signedPoints (bunStack X (hopfGroup k H))).obj := (b, SingleObj.star _)
  refine ⟨w, ⟨(⟨(ComposableArrows.mk₀ C, (toAnimated k).app _ R), ComposableArrows.ext₀ rfl⟩, R),
    rfl⟩, rfl, dgPoint_ext ?_ ?_⟩
  · have hlift : ∀ (c : ComposableArrows (HeckeChain χ hχ) 0)
        (h : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i)), c = ComposableArrows.mk₀ (.left A) →
        (HeckeChain.IsBunLevel χ hχ).lift c h ⋙ HeckeChain.bunRoots χ hχ =
          (ComposableArrows.mk₀ (sqrtSectionPoint e b) : ComposableArrows _ 0) := by
      rintro c h rfl
      exact ComposableArrows.ext₀ rfl
    exact (hlift _ _ ((congrArg (fun t => (pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ hχ).app _ t) hv).trans (key h₂))).trans
        (ComposableArrows.ext₀ rfl)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (bunIdentityPoint_algebra χ hχ) _)
      _).trans ((congrArg ((pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
        (toAnimated k)).app _) hv).trans (key h₃))

include e in
/-- **The sheaf of the automorphic family of a half-twisted crystal on bundles is not always
zero**: some has homology at a trivial bundle. -/
theorem exists_fromBunSheaves_not_isZeroInDegree :
    ∃ (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
      (w : (partPoints (globalOperations χ hχ)
        (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0)) _⦋0⦌),
      ¬ IsZeroInDegree (((globalAutomorphicFamily.fromBunSheaves χ hχ).app _ F).1.1.2.1.app _ w)
        0 := by
  obtain ⟨F, hF⟩ := exists_halfTwisted_not_isZeroInDegree e
  obtain ⟨w, z, hz, hw⟩ := exists_unitRootPoint e χ hχ
  refine ⟨F, w, fun h => hF z hz ?_⟩
  rw [← hw]
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app
    (globalHeckeSheaves.sectionsToSimplex_eq χ hχ eq_bunPosition.{u} F.1) (op ⦋0⦌)) w
  exact hs ▸ h

end LanglandsTheory

end
