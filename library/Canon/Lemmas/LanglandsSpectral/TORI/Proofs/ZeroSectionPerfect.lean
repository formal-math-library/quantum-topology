import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleDualisable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitGenerated
import Canon.Bridge.Proofs.DerivedGeometry.ZeroSectionInd
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.DerivedGeometry.SingularityFunctional
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsSections
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.LanglandsSpectral.TORI.DualisableAlong

/-!
# The coherent sheaves supported in the zero section of a perfect quasi-smooth stack

On a quasi-smooth stack a coherent sheaf with singular support in the zero section has compact,
hence perfect, values on the affines smooth over it, so by descent it is dualisable.  If the stack
is perfect these sheaves are its compact objects, so their inclusion exhibits the quasi-coherent
sheaves as their Ind-completion (Arinkin–Gaitsgory, Theorem 4.2.6).  No global complete
intersection presentation enters.

## Main results

* `LanglandsSpectral.isPerfectObject_of_mem_supportedCoherent_zeroSection`
* `LanglandsSpectral.isIndCompletion_supportedCoherent_of_isPerfectArtinStack`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack
open SSet hiding fullSubcomplex
open scoped Cardinal

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- Coherent modules with singular support in the zero section over an algebra of finite type with
differentials perfect of Tor amplitude `[0, 1]` are perfect. -/
theorem isPerfect_of_isCoherentWithSupport_zeroSection
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) [Algebra.FiniteType k R.1.zeroHomology]
    (hA : (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1) (x : (moduleCategory R) _⦋0⦌)
    (hx : x ∈ zeroSectionObjects R) :
    ∀ a, ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.IsPerfect := by
  have hcol : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have hc := isCardinalCompact_of_isCoherentWithSupport_zeroSection hA hx
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  intro a
  exact ((isSmall_of_isCardinalCompact hcol hc).isRetractOfFinite).isPerfect

variable {Y : Prestack k}

/-- **On a quasi-smooth stack coherent sheaves with singular support in the zero section are
perfect.** -/
theorem isPerfectObject_of_mem_supportedCoherent_zeroSection (hY : IsQuasiSmoothStack Y)
    (hΔ : HasAffineDiagonal Y.proj) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ (supportedCoherent Y (zeroSectionCondition Y)).obj (op ⦋0⦌)) :
    IsPerfectObject Y x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_smoothPoints Y
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hd := descends_smoothPoints Y
    (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack Y
      (hY.isArtinStack hΔ))
  refine isPerfectObject_of_descends_along (fun _ _ h => h.isDualisable) Y (smoothPoints Y).ι hd
    fun y => ?_
  have hval := (vertex_mem_fullSubcomplex_iff x).1 hx y
  rw [sectionValue_eq_underlyingEvaluation,
    zeroSectionCondition_apply Y hft hY.isQuasiSmoothAlgebra] at hval
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶
    DerivedGeometry.Mod v)
      (hF : F ≫ modProj v = qcohProj Y),
      Algebra.FiniteType k (CommDGAlgCat.zeroHomology (algebraOf v).1) →
      (DG.differentials (algebraOf v).1).IsPerfectOfTorAmplitude 0 1 →
      IsCoherentWithSupport (algebraOf v) (DG.zeroSectionLocus (algebraOf v).1)
        ((F ≫ (DerivedGeometry.Mod v).ι).app _ x.1) →
        ∀ a, ((tupleOf ((F ≫ (DerivedGeometry.Mod v).ι).app _ x.1)).obj a).toDGModule.IsPerfect from
    key _ _ (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y _).1
      (hft y) (hY.isQuasiSmoothAlgebra y) hval
  intro v F hF
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  intro hfin hdiff hsupp
  have : Algebra.FiniteType k R.1.zeroHomology := hfin
  exact isPerfect_of_isCoherentWithSupport_zeroSection R hdiff
    ((InfinityCat.underlyingMap F hF).app _ x) hsupp

/-- **On a perfect quasi-smooth stack the quasi-coherent sheaves are the Ind-completion of the
coherent sheaves with singular support in the zero section.** -/
theorem isIndCompletion_supportedCoherent_of_isPerfectArtinStack (hY : IsQuasiSmoothStack Y)
    (hP : IsPerfectArtinStack Y) :
    IsIndCompletion.{u} (supportedCoherent Y (zeroSectionCondition Y)).ι := by
  obtain ⟨hY', hgen, hdual⟩ := hP
  have := hgen.1
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hco : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsNoetherianRing
          (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
        (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).IsCoherent :=
    fun y => have := hft y; ⟨Algebra.FiniteType.isNoetherianRing k _,
      isCoherent_self _ (hY.isQuasiSmoothAlgebra y)⟩
  have hq : (supportedCoherent Y (zeroSectionCondition Y) : SSet.{u + 1}).Quasicategory :=
    quasicategory_fullSubcomplex _
  refine ⟨hq, hgen.1, fun K hK p _ => hgen.2.1 K hK p,
    (FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (isFullyFaithful_fullSubcomplex_ι _), fun a => ?_, fun P hP hcl x => ?_⟩
  · exact (hdual _).2 (isDualisable_of_isPerfectObject Y (fun _ _ h => h.isDualisable)
      (isPerfectObject_of_mem_supportedCoherent_zeroSection hY hY'.2.1 a.2))
  · obtain ⟨S, -, hS, hgenS⟩ := hgen.2.2.2
    obtain ⟨K, hK, p, c, hfil, hpS, hc, rfl⟩ := hgenS x
    refine hcl K hK p c hfil hc fun j => hP ⟨_, ?_⟩
    exact mem_supportedCoherent_of_isPerfectObject hco
      (fun y => (zeroSectionCondition_apply Y hft hY.isQuasiSmoothAlgebra y).ge)
      (isPerfectObject_of_isDualisable Y ((hdual _).1 (hS _ (hpS j))))

end LanglandsSpectral

end
