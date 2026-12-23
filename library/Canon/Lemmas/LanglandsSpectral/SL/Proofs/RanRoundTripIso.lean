import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEvaluationFibres
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsRanSpace
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripTransport

/-!
# The round trip of evaluation over the Ran space is the identity

Let the local systems form a perfect Artin stack, let the restrictions to tuples have affine
fibres over them and let pullback to `Maps(X_dR, W) × Ran` be universally left adjointable.  Then
some natural isomorphism identifies `p_! ev^* ev_* p^*` with the identity on homotopy categories,
as soon as the left adjoint of pullback carries the pushforward of the unit from the pairs of
local systems equal near a finite set to that from the diagonal.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.exists_roundTrip_ranEvaluation`: the criterion.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

/-- The functor of homotopy categories of pullback is that of colours. -/
theorem nonempty_pullbackHo_underlyingToColours (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {Y Z : Prestack k} (f : Y ⟶ Z) :
    Nonempty (underlyingToColours (qcohMonoidal hq Z) ⋙ colourPullback hq f ≅
      pullbackHo f ⋙ underlyingToColours (qcohMonoidal hq Y)) :=
  ⟨underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback hq f)⟩

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)

/-- **The round trip of evaluation over the Ran space is the identity**, as soon as its kernel
is that of the identity. -/
theorem exists_roundTrip_ranEvaluation (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hL : IsPerfectArtinStack (localSystems X W))
    (hT : IsUniversallyLeftAdjointable (prod.fst (localSystems X W) (ranSpace X)))
    (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (dgPointsMap (pathReplacement.proj
          (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
            (restrictToTuple X W (ULift.down I).carrier)))))
    (hK : ∀ {Γ} (_ : colourPullback hq (evaluationPairMap (ranEvaluation X W)) ⊣ Γ) {push'}
      (_ : push' ⊣ colourPullback hq
        (prod.fst (prod (localSystems X W) (localSystems X W)) (ranSpace X))) {Δ}
      (_ : colourPullback hq (prod.lift (𝟙 (localSystems X W)) (𝟙 (localSystems X W))) ⊣ Δ),
      Nonempty (push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _))) :
    ∃ (G : sheavesHo (prod (localSystems X W) (ranSpace X)) ⥤ sheavesHo (ranSpread X W))
      (_ : pullbackHo (ranEvaluation X W) ⊣ G)
      (push : sheavesHo (prod (localSystems X W) (ranSpace X)) ⥤ sheavesHo (localSystems X W))
      (_ : push ⊣ pullbackHo (prod.fst (localSystems X W) (ranSpace X))),
      Nonempty ((pullbackHo (prod.fst (localSystems X W) (ranSpace X)) ⋙ G) ⋙
        (pullbackHo (ranEvaluation X W) ⋙ push) ≅ 𝟭 _) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  let L := localSystems X W
  let T := ranSpace X
  let ev := ranEvaluation X W
  have h := isAffineMorphism_points_fibreToProd_ranEvaluation X W haff
  have hev := qcoh_perfect_fibres_of_affine (prod.fst L T) ev hL h
  obtain ⟨G₀, ⟨a₀⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres ev hev
    (underlyingQCat (qcohMonoidal hq (prod L T))).property
    (underlyingQCat (qcohMonoidal hq (ranSpread X W))).property
  let a₀' : InfinityCat.Adjunction (qcatPullback hq ev) G₀ := a₀
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq ev) a₀'
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourPullback hq ev)
  have := isRightAdjoint_colourPullback hq hT
  let adjp := CategoryTheory.Adjunction.ofIsRightAdjoint (colourPullback hq (prod.fst L T))
  have := isRightAdjoint_colourPullback hq
    (hT.of_isPullback (leftFibrations_points_prodFst L T) (isPullback_prodMap_snd L T))
  let adjb := CategoryTheory.Adjunction.ofIsRightAdjoint
    (colourPullback hq (prod.fst (prod L L) T))
  obtain ⟨Γ, adjr, hr⟩ := exists_adjunction_iso_tensorLeft hq (evaluationPairMap ev)
    (isAffineMorphism_evaluationPairMap ev h)
  have hLL := isPerfectArtinStack_prod_of_perfect hL hL
  obtain ⟨Gd, ⟨ad⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange (prod.lift (𝟙 L) (𝟙 L))
    (underlyingQCat (qcohMonoidal hq L)).property
    (underlyingQCat (qcohMonoidal hq (prod L L))).property hL hLL
  let ad' : InfinityCat.Adjunction (qcatPullback hq (prod.lift (𝟙 L) (𝟙 L))) Gd := ad
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (prod.lift (𝟙 L) (𝟙 L))) ad'
  let adjΔ := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (colourPullback hq (prod.lift (𝟙 L) (𝟙 L)))
  obtain ⟨k₀⟩ := hK adjr adjb adjΔ
  obtain ⟨i⟩ := nonempty_evaluationRoundTrip_iso_id hq hL hT ev hev adj adjp adjr hr adjb adjΔ k₀
  obtain ⟨iF⟩ := nonempty_pullbackHo_underlyingToColours hq ev
  obtain ⟨iP⟩ := nonempty_pullbackHo_underlyingToColours hq (prod.fst L T)
  have := isEquivalence_underlyingToColours (qcohMonoidal hq (ranSpread X W))
  have := isEquivalence_underlyingToColours (qcohMonoidal hq (prod L T))
  have := isEquivalence_underlyingToColours (qcohMonoidal hq L)
  exact exists_roundTrip_transport (underlyingToColours (qcohMonoidal hq (ranSpread X W)))
    (underlyingToColours (qcohMonoidal hq (prod L T))) (underlyingToColours (qcohMonoidal hq L))
    adj adjp i iF iP

end LanglandsSpectral

end
