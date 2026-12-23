import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationPerfect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanAdjointable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanCouniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanRoundTripIso
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripReduction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsBridge
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsRanColimit

/-!
# Spectral localisation from the kernel over the Ran space

Affine fibres of restriction to tuples give continuity of evaluation and, over the Ran space, base
change.  The round trips are then computed by the functions on pairs of points with equal
restrictions to finite subsets: spectral localisation holds as soon as their homology along the
Ran space is the structure sheaf of the diagonal (Gaitsgory, *Outline of the proof of the
geometric Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.spectralLocalisation_of_kernel`: the reduction.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open DerivedGeometry.Prestack InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.MapEdge
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **Spectral localisation from the kernel over the Ran space.** -/
theorem spectralLocalisation_of_kernel (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      Prestack.IsPerfectArtinStack (localSystems X BG) ∧
      (∀ I, @InfinityCat.IsPresentable.{u} ((spreadSheaves X BG).obj I)
        (quasicategory_spreadSheaves X BG I)) ∧
      (∀ (I : SurjectionIndex.{u}) (U : Prestack k)
        (u₀ : U ⟶ spreadPrestack X BG (ULift.down I).carrier),
        (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
          IsAffineMorphism (dgPointsMap (pathReplacement.proj
            (fibreToProd (forgetTuple X BG (ULift.down I).carrier) u₀
              (restrictToTuple X BG (ULift.down I).carrier))))) ∧
      (∀ {Γ} (_ : Prestack.colourPullback hq (evaluationPairMap (ranEvaluation X BG)) ⊣ Γ)
        {push'} (_ : push' ⊣ Prestack.colourPullback hq
          (Prestack.prod.fst (Prestack.prod (localSystems X BG) (localSystems X BG)) (ranSpace X)))
        {Δ} (_ : Prestack.colourPullback hq
          (Prestack.prod.lift (𝟙 (localSystems X BG)) (𝟙 (localSystems X BG))) ⊣ Δ),
        Nonempty (push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _)))) :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
    let LS : SSet.{u + 1} := Prestack.QCoh (localSystems X BG)
    let pRep := restrictionFamily.proj (spreadSheaves X BG)
    let pLS := restrictionFamily.proj (sheavesWithTuples X BG)
    ∃ (_ : LS.Quasicategory) (_ : (LS ⊗ surjectionBase.{u}).Quasicategory)
      (_ : (restrictionFamily (sheavesWithTuples X BG)).Quasicategory)
      (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨LS ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint pLS (snd LS surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X BG)) P ∧
      ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X BG) ⟶ C.obj),
        IsFamilyColimit.{u} pRep j ∧
        ∃ L : C ⟶ (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}),
          SSet.PreservesSmallColimits.{u} L.hom ∧
          AreNaturallyEquivalentOver (snd LS surjectionBase.{u})
            (lift (j ≫ L.hom) pRep) (evaluationPullback X BG ≫ P.hom) ∧
          ∃ R : (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ C,
            Nonempty (InfinityCat.Adjunction L R) ∧ InfinityCat.IsFullyFaithful R.hom ∧
              SSet.PreservesSmallColimits.{u} R.hom := by
  refine spectralLocalisation_of_counits X H fun BG η hη => ?_
  obtain ⟨hL, hW, haff, hK⟩ := hBG BG η hη
  have := Prestack.quasicategory_qcoh (localSystems X BG)
  have hev := fun I => exists_cocontinuous_adjoint_evaluation_of_affine X BG I hL (haff I)
  refine ⟨hL.2.1.isPresentable, hW, hev,
    fun P adjP _ _ e' adj _ d c c₀ c₁ hc => ?_⟩
  obtain ⟨G, a, push, b, hi⟩ := exists_roundTrip_ranEvaluation X BG hq hL
    (isUniversallyLeftAdjointable_prodFst_ranSpace X _) haff hK
  exact isColimitCocone_roundTrip_ranSpace X BG hev a b hi
    (fun d g θ hθ => isCouniversalOnPowers_of_bijective X BG hL haff θ hθ) P adjP
    (fun d g θ hu h h₀ h₁ hh => isColimitCocone_sectionArrow_ranEvaluation X BG
      (hasColimitsOfShape_surjectionBase hL.2.1.isPresentable)
      P adjP d g θ hu h h₀ h₁ hh) e' adj d c c₀ c₁ hc

end LanglandsSpectral

end
