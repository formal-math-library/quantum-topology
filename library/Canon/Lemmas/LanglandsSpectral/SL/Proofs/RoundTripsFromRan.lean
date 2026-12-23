import Canon.LanglandsStatement.SpectralLocalisation.Proofs.Values
import Canon.Lemmas.LanglandsSpectral.SL.FibrewiseTranspose
import Canon.Lemmas.LanglandsSpectral.SL.RanCones
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripsOverVertex
import Canon.Lemmas.LanglandsStatement.Proofs.SpectralLocalisationDiagonals
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable

/-!
# The round trips of spectral localisation from one arrow over the Ran space

Given compatible maps of the `W_{X^I}` and of the `Maps(X_dR, W) × (X^I)_dR` to prestacks `W₀`
and `Y₀`, as to those over the Ran space, suppose that for each `d` some arrow
`θ : ev₀^* g ⟶ p₀^* d` restricts at each `I` to a couniversal arrow for `ev_I^*` and gives, along
the left adjoints of forgetting, a colimit cocone with vertex `d`.  Then the two counits exhibit
each `d` as the colimit of its round trips.

## Main results

* `LanglandsSpectral.isColimitCocone_roundTrip_of_ran`: the criterion.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open SSet.Truncated (HomotopyCategory)
open InfinityCat.Monadicity (objVertex)

noncomputable section

namespace LanglandsSpectral

open InfinityCat.MapEdge

/-- The value at a finite set of the map of a cone. -/
theorem restrictionValue_cone {D : SurjectionIndex.{u} ⥤ SSet.{u + 1}} {C : SSet.{u + 1}}
    (β : (Functor.const _).obj C ⟶ D) (I : SurjectionIndex.{u}) :
    β.app I ≫ restrictionValue D I =
      lift (𝟙 C) (SSet.const (opObjEquiv.symm (objVertex I))) ≫ restrictionFamilyCone β := by
  ext n x
  exact congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (InfinityCat.lift_relativeNerveCone (G := D ⋙ opFunctor) (C := C.op)
      { app := fun J => opFunctor.map (β.app J)
        naturality := fun J K f => (Category.id_comp _).trans ((congrArg opFunctor.map
          ((Category.id_comp _).symm.trans (β.naturality f))).trans (opFunctor.map_comp _ _)) } I)
    _) (opObjEquiv.symm x)).symm

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- A transposed transformation of sections of families is invertible when at each finite set
the restricted arrow is couniversal. -/
theorem isInvertibleTransformation_transpose_of_cone
    {D D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}} [Quasicategory (restrictionFamily D)]
    [Quasicategory (restrictionFamily D')] (α : D ⟶ D')
    (hp : IsCoCartesianFibration (restrictionFamily.proj D))
    (hq : IsCoCartesianFibration (restrictionFamily.proj D'))
    (hF : ∀ e, IsCoCartesianEdge (restrictionFamily.proj D) e →
      IsCoCartesianEdge (restrictionFamily.proj D') ((restrictionFamilyMap α).app _ e))
    (hfib : ∀ v, ∃ (_ : Quasicategory (fibre (restrictionFamily.proj D) v : SSet.{u + 1}))
      (_ : Quasicategory (fibre (restrictionFamily.proj D') v : SSet.{u + 1}))
      (G : (⟨(fibre (restrictionFamily.proj D') v : SSet.{u + 1}), inferInstance⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨(fibre (restrictionFamily.proj D) v : SSet.{u + 1}), inferInstance⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        (fibreMap (restrictionFamilyMap α) (restrictionFamilyMap_proj α) v)) G))
    {F : (⟨restrictionFamily D, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨restrictionFamily D', inferInstance⟩} (hFα : F.hom = restrictionFamilyMap α)
    {e' : (⟨restrictionFamily D', inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨restrictionFamily D, inferInstance⟩}
    (adj : InfinityCat.Adjunction F e')
    {C C' : SSet.{u + 1}} (β : (Functor.const _).obj C ⟶ D)
    (β' : (Functor.const _).obj C' ⟶ D') (φ : C ⟶ C')
    (hφ : β ≫ α = (Functor.const _).map φ ≫ β') {g : C _⦋0⦌} {c : C' _⦋0⦌}
    (θ : Edge (φ.app _ g) c)
    (hbc : ∀ (I : SurjectionIndex.{u})
      (m : Edge ((α.app I).app _ ((β.app I).app _ g)) ((β'.app I).app _ c)),
      m.edge = (β'.app I).app _ θ.edge →
      ∀ Z : ((truncation 2).obj (D.obj I)).HomotopyCategory,
        Function.Bijective fun ψ : Z ⟶ HomotopyCategory.mk ((β.app I).app _ g) =>
          (Truncated.mapHomotopyCategory ((truncation 2).map (α.app I))).map ψ ≫
            HomotopyCategory.homMk m.toTruncated)
    {σ : surjectionBase.{u} ⟶ restrictionFamily D}
    (hσ : σ = lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫ restrictionFamilyCone β)
    {f : surjectionBase.{u} ⟶ restrictionFamily D'}
    {a : surjectionBase.{u} ⊗ Δ[1] ⟶ restrictionFamily D'}
    (ha : a = sectionArrow (restrictionFamilyCone β') θ) (a₀ : ι₀ ≫ a = σ ≫ F.hom)
    (a₁ : ι₁ ≫ a = f) {τ : surjectionBase.{u} ⊗ Δ[1] ⟶ restrictionFamily D}
    (τ₀ : ι₀ ≫ τ = σ) (τ₁ : ι₁ ≫ τ = f ≫ e'.hom)
    (hτ : cls (σ ▷ Δ[1] ≫ adj.unit) (adj.ι₀_whisker_unit σ) (adj.ι₁_whisker_unit σ) ≫
        cls (f := (σ ≫ F.hom) ≫ e'.hom) (g := f ≫ e'.hom) (a ≫ e'.hom)
          (by rw [← Category.assoc, a₀]) (by rw [← Category.assoc, a₁]) = cls τ τ₀ τ₁) :
    InfinityCat.IsInvertibleTransformation τ := by
  obtain ⟨F⟩ := F
  obtain rfl : F = restrictionFamilyMap α := hFα
  have : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  rw [MapEdge.isInvertibleTransformation_iff τ τ₀ τ₁]
  intro b
  obtain ⟨I, rfl⟩ := exists_eq_objVertex b
  refine isIso_component_of_transpose adj a₀ a₁ τ₀ τ₁ hτ _ ?_
  obtain ⟨i, hi⟩ := exists_iso_fibre_restrictionFamily D I
  obtain ⟨i', hi'⟩ := exists_iso_fibre_restrictionFamily D' I
  let v := opObjEquiv.symm (objVertex I)
  let m : Edge ((α.app I).app _ ((β.app I).app _ g)) ((β'.app I).app _ c) :=
    Edge.mk ((β'.app I).app _ θ.edge)
      ((θ.map (β'.app I)).src_eq.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg (fun t => NatTrans.app t I) hφ).symm _) g))
      (θ.map (β'.app I)).tgt_eq
  refine isIso_transpose_component_of_fibre_iso _ (restrictionFamilyMap_proj α) hp hq hF hfib adj
    i i' (α.app I) ?_ m (hbc I m rfl) a₀ a₁ v ?_ ?_
  · rw [← cancel_mono (fibre _ _).ι]
    simp only [Category.assoc, InfinityCat.fibreMap, Subcomplex.lift_ι]
    rw [hi', reassoc_of% hi]
    exact (restrictionValue_map _ α I).symm
  · subst hσ
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hi _) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (restrictionValue_cone β I) _) g)).trans ?_
    refine congrArg (fun q => (restrictionFamilyCone β).app _ q) (Prod.ext ?_ ?_)
    · exact ((congrArg (fun t : ⦋0⦌ ⟶ ⦋0⦌ => C.map t.op g) (Subsingleton.elim _ (𝟙 _))).trans
        (Functor.map_id_apply C _ g)).symm
    · refine Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋0⦌ => surjectionBase.{u}.map t.op v)
        (Subsingleton.elim _ (𝟙 _))) ?_
      exact Functor.map_id_apply surjectionBase.{u} _ v
  · subst ha
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hi' _) _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (restrictionValue_cone β' I) _) θ.edge)).symm
    rw [sectionArrow, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp,
      SSet.yonedaEquiv_comp]
    refine congrArg (fun q => (restrictionFamilyCone β').app _ q) (Prod.ext ?_ ?_)
    · exact SSet.yonedaEquiv.apply_symm_apply θ.edge
    · exact congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => surjectionBase.{u}.map t.op v) (Subsingleton.elim _ _)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (W : Prestack k) {W₀ Y₀ : Prestack k} (ev₀ : Y₀ ⟶ W₀) (p₀ : Y₀ ⟶ localSystems X W)
  (s : ∀ I : SurjectionIndex.{u}, spreadPrestack X W (ULift.down I).carrier ⟶ W₀)
  (hs : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    spreadDiagonal X W (ULift.down f).toFun ≫ s I = s J)
  (t : ∀ I : SurjectionIndex.{u}, localSystemsWithTuples X W (ULift.down I).carrier ⟶ Y₀)
  (ht : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    tupleChange X W (ULift.down f).toFun ≫ t I = t J)

/-- **The round trips from one arrow over the Ran space.** -/
theorem isColimitCocone_roundTrip_of_ran
    (hsq : ∀ I : SurjectionIndex.{u},
      restrictToTuple X W (ULift.down I).carrier ≫ s I = t I ≫ ev₀)
    (htp : ∀ I : SurjectionIndex.{u}, t I ≫ p₀ = forgetTuple X W (ULift.down I).carrier)
    (hev : ∀ I, ∃ r : (⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        ((evaluationTransformation X W).app I) :
          (⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩ :
            SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩) r) ∧
      SSet.PreservesSmallColimits.{u} r.hom)
    [Quasicategory (restrictionFamily (spreadSheaves X W))]
    [Quasicategory (restrictionFamily (sheavesWithTuples X W))]
    [Quasicategory ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
    [Quasicategory (Prestack.QCoh (localSystems X W) : SSet.{u + 1})]
    (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩)
    (adjP : InfinityCat.Adjunction P (ObjectProperty.homMk (forgetPullback X W)))
    (e' : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨restrictionFamily (spreadSheaves X W), inferInstance⟩)
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (evaluationPullback X W)) e')
    {d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    {g : (Prestack.QCoh W₀ : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((Prestack.underlyingPullback ev₀).app _ g)
      ((Prestack.underlyingPullback p₀).app _ d))
    (hbc : ∀ (I : SurjectionIndex.{u})
      (m : Edge (((evaluationTransformation X W).app I).app _
          (((spreadConeTransformation X W s hs).app I).app _ g))
        (((tuplesConeTransformation X W t ht).app I).app _
          ((Prestack.underlyingPullback p₀).app _ d))),
      m.edge = ((tuplesConeTransformation X W t ht).app I).app _ θ.edge →
      ∀ Z : ((truncation 2).obj ((spreadSheaves X W).obj I)).HomotopyCategory,
        Function.Bijective fun φ : Z ⟶
            HomotopyCategory.mk (((spreadConeTransformation X W s hs).app I).app _ g) =>
          (Truncated.mapHomotopyCategory ((truncation 2).map
            ((evaluationTransformation X W).app I))).map φ ≫
              HomotopyCategory.homMk m.toTruncated)
    (hcol : ∀ (h : surjectionBase.{u} ⊗ Δ[1] ⟶
        (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
      (h₀ : ι₀ ≫ h = ((lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫ spreadCone X W s hs) ≫
        evaluationPullback X W) ≫ P.hom ≫ fst _ surjectionBase.{u})
      (h₁ : ι₁ ≫ h = SSet.const d),
      cls (g := (lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W) ≫ P.hom ≫
            fst _ surjectionBase.{u})
          (sectionArrow (tuplesCone X W t ht) θ ≫ P.hom ≫ fst _ surjectionBase.{u})
          (by rw [reassoc_of% ι₀_sectionArrow (tuplesCone X W t ht) θ]
              simp [reassoc_of% spreadCone_evaluationPullback X W s hs t ht ev₀ hsq])
          (by rw [reassoc_of% ι₁_sectionArrow (tuplesCone X W t ht) θ]
              simp [← tuplesCone_forgetPullback X W t ht p₀ htp]) ≫
        cls (g := SSet.const d) (lift (SSet.const d) (𝟙 surjectionBase.{u}) ▷ Δ[1] ≫
            adjP.counit ≫ fst _ surjectionBase.{u})
          (by simp [ι₀_comp_assoc, reassoc_of% adjP.ι₀_counit])
          (by simp [ι₁_comp_assoc, reassoc_of% adjP.ι₁_counit]) = cls h h₀ h₁ →
        IsColimitCocone h d)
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
  let R : SSet.QCat.{u + 1} := ⟨restrictionFamily (spreadSheaves X W), inferInstance⟩
  let M : SSet.QCat.{u + 1} := ⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩
  let ev : R ⟶ M := ObjectProperty.homMk (evaluationPullback X W)
  refine isColimitCocone_counits_of_arrow (R := R) (M := M) (e := ev) (e' := e') adj
    (P.hom ≫ fst _ surjectionBase.{u}) (forgetPullback X W)
    (adjP.counit ≫ fst _ surjectionBase.{u}) (by simp [reassoc_of% adjP.ι₀_counit])
    (by simp [reassoc_of% adjP.ι₁_counit]) (spreadCone X W s hs) (tuplesCone X W t ht)
    (Prestack.underlyingPullback ev₀) (Prestack.underlyingPullback p₀)
    (spreadCone_evaluationPullback X W s hs t ht ev₀ hsq)
    (tuplesCone_forgetPullback X W t ht p₀ htp) θ ?_ ?_ c
    (by rw [c₀]; simp only [Category.assoc]; rfl) c₁ ?_
  · intro τ τ₀ τ₁ hτ
    have hv := quasicategory_spreadSheaves X W
    have hw := quasicategory_sheavesWithTuples X W
    have hdiag : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
        Prestack.IsUniversallyLeftAdjointable (tuplesDiagonal X (ULift.down f).toFun) :=
      fun f => isUniversallyLeftAdjointable_tuplesDiagonal X f
    have hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J), _ := fun {I J} f =>
      exists_adjunction_spreadSheaves_map X W Prestack.quasicategory_qcoh hdiag f
    have hl' : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J), _ := fun {I J} f =>
      exists_adjunction_sheavesWithTuples_map X W Prestack.quasicategory_qcoh hdiag f
    refine isInvertibleTransformation_transpose_of_cone (evaluationTransformation X W)
      (isCoCartesianFibration_restrictionFamily_proj hv hl)
      (isCoCartesianFibration_restrictionFamily_proj hw hl')
      (fun e he => isCoCartesianEdge_evaluationPullback X W hv hw hl hl'
        (fun f y => exists_universal_edge_evaluation X W Prestack.quasicategory_qcoh hdiag f y) he)
      (fun v => by
        obtain ⟨h₁, h₂, G, hG, -⟩ := exists_rightAdjoint_fibre_restrictionFamilyMap hv hw
          (evaluationTransformation X W) hev (restrictionFamilyMap_proj _) rfl v
        exact ⟨h₁, h₂, G, hG⟩)
      (F := ev) rfl adj (spreadConeTransformation X W s hs) (tuplesConeTransformation X W t ht)
      (Prestack.underlyingPullback ev₀) ?_ θ hbc rfl rfl
      ((ι₀_sectionArrow _ θ).trans (Eq.trans (by simp [tuplesCone])
        ((Category.assoc _ _ _).trans (congrArg (lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫ ·)
          (spreadCone_evaluationPullback X W s hs t ht ev₀ hsq))).symm))
      ((ι₁_sectionArrow _ θ).trans (Eq.trans (by simp [tuplesCone])
        (congrArg (lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ ·)
          (tuplesCone_forgetPullback X W t ht p₀ htp)))) τ₀ τ₁ hτ
    ext I : 2
    exact (underlyingPullback_comp _ _).symm.trans
      ((congrArg Prestack.underlyingPullback (hsq I)).trans (underlyingPullback_comp _ _))
  · intro h h₀ h₁ hh
    exact hcol h h₀ h₁ hh
  · exact (cls_comp_congr_eq (by simp only [Category.assoc]; rfl)
        (by simp only [Category.assoc]) rfl
      (by simp only [Category.assoc]) rfl rfl hc)

end LanglandsSpectral

end
