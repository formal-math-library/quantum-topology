import Canon.Lemmas.LanglandsSpectral.SL.CounitUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsFromRan
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsRanSpace

/-!
# Each sheaf is the colimit of its round trips over the Ran space

Let `ev : Maps(X_dR, W) × Ran ⟶ W_Ran` be evaluation and `p` the projection to `Maps(X_dR, W)`.
If some natural isomorphism identifies `p_! ev^* ev_* p^*` with the identity on homotopy
categories, the counits of `ev^* ⊣ ev_*` at the pullbacks are universal for `p^*`.  With base
change to the powers of the curve and colimits along the left adjoints of forgetting, the two
counits then exhibit each sheaf as the colimit of its round trips.

## Main results

* `LanglandsSpectral.isColimitCocone_roundTrip_ranSpace`: the criterion.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

open InfinityCat.MapEdge

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (W : Prestack k)

/-- **The round trips from a natural isomorphism over the Ran space.** -/
theorem isColimitCocone_roundTrip_ranSpace
    (hev : ∀ I, ∃ r : (⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        ((evaluationTransformation X W).app I) :
          (⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩ :
            SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩) r) ∧
      SSet.PreservesSmallColimits.{u} r.hom)
    {G : sheavesHo (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) ⥤
      sheavesHo (ranSpread X W)}
    (a : pullbackHo (ranEvaluation X W) ⊣ G)
    {push : sheavesHo (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) ⥤
      sheavesHo (localSystems X W)}
    (b : push ⊣ pullbackHo (Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X)))
    (hi : Nonempty ((pullbackHo (Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X)) ⋙
      G) ⋙ (pullbackHo (ranEvaluation X W) ⋙ push) ≅ 𝟭 _))
    (hbc : ∀ (d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌)
      (g : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge ((Prestack.underlyingPullback (ranEvaluation X W)).app _ g)
        ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
          (Prestack.ranSpace X))).app _ d)),
      (∀ Z, Function.Bijective (pullbackThen (ranEvaluation X W) (edgeHo θ) Z)) →
      IsCouniversalOnPowers X W θ)
    [Quasicategory (restrictionFamily (spreadSheaves X W))]
    [Quasicategory (restrictionFamily (sheavesWithTuples X W))]
    [Quasicategory ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
    [Quasicategory (Prestack.QCoh (localSystems X W) : SSet.{u + 1})]
    (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩)
    (adjP : InfinityCat.Adjunction P (ObjectProperty.homMk (forgetPullback X W)))
    (hbridge : ∀ (d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌)
      (g : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge ((Prestack.underlyingPullback (ranEvaluation X W)).app _ g)
        ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
          (Prestack.ranSpace X))).app _ d)),
      (pullbackHo (Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X))).IsUniversalArrowTo
        (M := HomotopyCategory.mk _) (N := HomotopyCategory.mk d)
        (edgeHo θ) →
      ∀ (h : surjectionBase.{u} ⊗ Δ[1] ⟶ (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
      (h₀ : ι₀ ≫ h = ((lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫
          spreadCone X W (spreadRangeAt X W)
            fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective) ≫
        evaluationPullback X W) ≫ P.hom ≫ fst _ surjectionBase.{u})
      (h₁ : ι₁ ≫ h = SSet.const d),
      cls (g := (lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W) ≫ P.hom ≫
            fst _ surjectionBase.{u})
          (sectionArrow (tuplesCone X W (withTuplesRangeAt X W)
            fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective) θ ≫ P.hom ≫
              fst _ surjectionBase.{u})
          (ι₀_sectionArrow_tuplesCone X W (ranEvaluation X W) _
            (fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective) _ _ _
            (fun I => restrictToTuple_spreadRange X W (ULift.down I).carrier) θ)
          (ι₁_sectionArrow_tuplesCone X W _ _ _ _
            (fun I => withTuplesRange_fst X W (ULift.down I).carrier) θ) ≫
        cls (g := SSet.const d) (lift (SSet.const d) (𝟙 surjectionBase.{u}) ▷ Δ[1] ≫
            adjP.counit ≫ fst _ surjectionBase.{u})
          (by simp [ι₀_comp_assoc, reassoc_of% adjP.ι₀_counit])
          (by simp [ι₁_comp_assoc, reassoc_of% adjP.ι₁_counit]) = cls h h₀ h₁ →
        IsColimitCocone h d)
    (e' : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨restrictionFamily (spreadSheaves X W), inferInstance⟩)
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (evaluationPullback X W)) e')
    (d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌)
    (c : surjectionBase.{u} ⊗ Δ[1] ⟶ (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    (c₀ : ι₀ ≫ c = lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W ≫
      e'.hom ≫ evaluationPullback X W ≫ P.hom ≫ fst _ surjectionBase.{u})
    (c₁ : ι₁ ≫ c = SSet.const d)
    (hc : cls (f := lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W ≫
          e'.hom ≫ evaluationPullback X W ≫ P.hom ≫ fst _ surjectionBase.{u})
          (g := lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W ≫
            P.hom ≫ fst _ surjectionBase.{u})
          ((lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W) ▷ Δ[1] ≫
            adj.counit ≫ P.hom ≫ fst _ surjectionBase.{u})
          (by simp [ι₀_comp_assoc, reassoc_of% adj.ι₀_counit])
          (by simp [ι₁_comp_assoc, reassoc_of% adj.ι₁_counit]) ≫
        cls (g := SSet.const d) (lift (SSet.const d) (𝟙 surjectionBase.{u}) ▷ Δ[1] ≫
            adjP.counit ≫ fst _ surjectionBase.{u})
          (by simp [ι₀_comp_assoc, reassoc_of% adjP.ι₀_counit])
          (by simp [ι₁_comp_assoc, reassoc_of% adjP.ι₁_counit]) = cls c c₀ c₁) :
    IsColimitCocone c d := by
  obtain ⟨i⟩ := hi
  let p := Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X)
  obtain ⟨g, θ, hc', hu⟩ := exists_edge_counit (ranEvaluation X W) a
    ((Prestack.underlyingPullback p).app _ d)
    (fun M η => (pullbackHo p).IsUniversalArrowTo (M := M) (N := HomotopyCategory.mk d) η)
    (isUniversalArrowTo_counit_of_iso a b i (HomotopyCategory.mk d))
  exact isColimitCocone_roundTrip_of_ran X W (ranEvaluation X W) p (spreadRangeAt X W)
    (fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective) (withTuplesRangeAt X W)
    (fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective)
    (fun I => restrictToTuple_spreadRange X W (ULift.down I).carrier)
    (fun I => withTuplesRange_fst X W (ULift.down I).carrier) hev P adjP e' adj θ
    (hbc d g θ hc') (hbridge d g θ hu) c c₀ c₁ hc

end LanglandsSpectral

end
