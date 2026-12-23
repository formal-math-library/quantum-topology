import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.RanContractible.PullbackRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanPowersLocality
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsRanSpace
import Canon.Lemmas.LanglandsSpectral.SL.RanCones
import Canon.Lemmas.LanglandsSpectral.SL.SectionsFullyFaithful
import Canon.Lemmas.LanglandsSpectral.SL.TransposedSections

/-!
# Universal arrows over the Ran space give colimit cocones over the powers

Sheaves on `Maps(X_dR, W) × Ran X` are fully faithful in the sections of the family of sheaves
on the products with the powers of the curve.  So if an arrow `θ : K ⟶ pr^* d` is universal from
`K`, then along the left adjoints of forgetting the tuples its restrictions give a colimit
cocone with vertex `d` (Lurie, *Higher topos theory*, Proposition 3.3.3.1 and Proposition
5.2.4.4).

## Main results

* `LanglandsSpectral.isColimitCocone_of_isUniversalArrowTo_ran`: the colimit cocone.
* `LanglandsSpectral.isColimitCocone_sectionArrow_ranEvaluation`: the case of an arrow from a
  sheaf pulled back along evaluation.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

open InfinityCat.MapEdge (cls)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The sheaves on a prestack as sections at the one-element finite set. -/
abbrev sheafFamily (Y : Prestack k) :
    (Prestack.dgPoints Y : SSet.{u + 1}) ⊗ (Prestack.QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  InfinityCat.sectionsAt.family (moduleFamilyProj k)
    (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1)

omit [CharZero k] in
/-- The base of the sections over dg points commutes with maps of prestacks. -/
theorem dgPointsMap_base {Y Z : Prestack k} (f : Y ⟶ Z) :
    Prestack.dgPointsMap f ≫ InfinityCat.sectionsAt.base
        (Prestack.dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1) =
      InfinityCat.sectionsAt.base (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) := by
  rw [InfinityCat.sectionsAt.base, InfinityCat.sectionsAt.base, lift_whiskerRight,
    lift_whiskerRight, comp_lift, comp_const, Category.id_comp, Category.id_comp,
    Prestack.dgPointsMap_algebra]

/-- The section of a pullback from local systems over the powers forgets the tuples. -/
theorem lift_const_tuplesCone (d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    lift (SSet.const ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
        (Prestack.ranSpace X))).app _ d)) (𝟙 surjectionBase.{u}) ≫
      tuplesCone X W (fun I => withTuplesRange X W (ULift.down I).carrier)
        (fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective) =
      lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W := by
  rw [← tuplesCone_forgetPullback X W _ _ _
    fun I => withTuplesRange_fst X W (ULift.down I).carrier, lift_whiskerRight_assoc, const_comp]

/-- **An arrow over the Ran space that is universal to the pullback gives a colimit cocone over
the powers of the curve.** -/
theorem isColimitCocone_of_isUniversalArrowTo_ran
    (hcol : HasColimitsOfShape surjectionBase.{u}
      (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    [Quasicategory (restrictionFamily (sheavesWithTuples X W))]
    [Quasicategory ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
    [Quasicategory (Prestack.QCoh (localSystems X W) : SSet.{u + 1})]
    (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩)
    (adjP : InfinityCat.Adjunction P (ObjectProperty.homMk (forgetPullback X W)))
    {K : (Prestack.QCoh (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) :
      SSet.{u + 1}) _⦋0⦌}
    {d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    (κ : Edge K ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
      (Prestack.ranSpace X))).app _ d))
    (hκ : (mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback
        (Prestack.prod.fst (localSystems X W) (Prestack.ranSpace X))))).IsUniversalArrowTo
      (M := HomotopyCategory.mk K) (N := HomotopyCategory.mk d)
      (HomotopyCategory.homMk κ.toTruncated))
    (h : surjectionBase.{u} ⊗ Δ[1] ⟶ (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    (h₀ : ι₀ ≫ h = (lift (SSet.const K) (𝟙 surjectionBase.{u}) ≫
      tuplesCone X W (fun I => withTuplesRange X W (ULift.down I).carrier)
        fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective) ≫
          P.hom ≫ fst _ surjectionBase.{u})
    (h₁ : ι₁ ≫ h = SSet.const d)
    (hh : cls (g := (lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W) ≫ P.hom ≫
          fst _ surjectionBase.{u})
        (sectionArrow (tuplesCone X W (fun I => withTuplesRange X W (ULift.down I).carrier)
          fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective) κ ≫ P.hom ≫
            fst _ surjectionBase.{u})
        (by rw [← Category.assoc, ι₀_sectionArrow])
        (by rw [← Category.assoc, ι₁_sectionArrow]
            exact congrArg (· ≫ P.hom ≫ fst _ _) (lift_const_tuplesCone X W d)) ≫
      cls (g := SSet.const d) (lift (SSet.const d) (𝟙 surjectionBase.{u}) ▷ Δ[1] ≫
          adjP.counit ≫ fst _ surjectionBase.{u})
        (by simp [ι₀_comp_assoc, reassoc_of% adjP.ι₀_counit])
        (by simp [ι₁_comp_assoc, reassoc_of% adjP.ι₁_counit]) = cls h h₀ h₁) :
    IsColimitCocone h d := by
  let R : Prestack k := Prestack.prod (localSystems X W) (Prestack.ranSpace X)
  let T := dgTupleDiagram X (localSystems X W)
  let toRan := tuplesToRan X (localSystems X W)
  have : Quasicategory (Prestack.QCoh R : SSet.{u + 1}) := Prestack.quasicategory_qcoh _
  have : Quasicategory (InfinityCat.sectionsAt (moduleFamilyProj k)
      (Prestack.dgPoints.algebra R ▷ NFin.{u + 1}) (NFin.pt 1) : SSet.{u + 1}) :=
    Prestack.quasicategory_qcoh R
  have : Quasicategory (surjectionBase.{u}) := SSet.JoyalHorn.quasicategory_op
  let ev : ∀ I : SurjectionIndex.{u},
      T.obj (op I) ⊗ (sheavesWithTuples X W).obj I ⟶ moduleFamily k :=
    fun I => sheafFamily (localSystemsWithTuples X W (ULift.down I).carrier)
  let leg : ∀ I : SurjectionIndex.{u}, T.obj (op I) ⟶ Prestack.dgPoints R :=
    fun I => toRan.app (op I)
  let α := tuplesConeTransformation X W (fun I => withTuplesRange X W (ULift.down I).carrier)
    fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective
  have hev : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      T.map f.op ▷ (sheavesWithTuples X W).obj I ≫ ev I =
        T.obj (op J) ◁ (sheavesWithTuples X W).map f ≫ ev J := fun {I J} f =>
    (DerivedGeometry.RanContractible.whiskerLeft_underlyingPullback_family
      (tupleChange X W (ULift.down f).toFun)).symm
  have hγ : ∀ I, T.obj (op I) ◁ α.app I ≫ ev I =
      leg I ▷ (Prestack.QCoh R : SSet.{u + 1}) ≫ sheafFamily R := fun I =>
    DerivedGeometry.RanContractible.whiskerLeft_underlyingPullback_family
      (withTuplesRange X W (ULift.down I).carrier)
  have hevq : ∀ I, ev I ≫ moduleFamilyProj k = fst _ _ ≫ leg I ≫ InfinityCat.sectionsAt.base
      (Prestack.dgPoints.algebra R ▷ NFin.{u + 1}) (NFin.pt 1) := fun I =>
    InfinityCat.sectionsAt.family_comp.trans
      (congrArg (fst _ _ ≫ ·) (dgPointsMap_base _).symm)
  have hleg : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      T.map f.op ≫ leg I = leg J := fun {I J} f =>
    (toRan.naturality f.op).trans (Category.comp_id _)
  have hinj : ∀ (I : SurjectionIndex.{u}) (n : SimplexCategory)
      (x y : ((sheavesWithTuples X W).obj I).obj (op n)),
      T.obj (op I) ◁ SSet.yonedaEquiv.symm x ≫ ev I =
        T.obj (op I) ◁ SSet.yonedaEquiv.symm y ≫ ev I → x = y :=
    fun I n x y e => SSet.yonedaEquiv.symm.injective (InfinityCat.sectionsAt.hom_ext e)
  have hsurj : ∀ (I : SurjectionIndex.{u}) (n : SimplexCategory)
      (l : T.obj (op I) ⊗ SSet.stdSimplex.obj n ⟶ moduleFamily k),
      l ≫ moduleFamilyProj k = fst _ _ ≫ leg I ≫ InfinityCat.sectionsAt.base
        (Prestack.dgPoints.algebra R ▷ NFin.{u + 1}) (NFin.pt 1) →
      (∀ (y : (SSet.stdSimplex.{u + 1}.obj n) _⦋0⦌)
        (e : (T.obj (op I)) _⦋1⦌), IsCoCartesianEdge (moduleFamilyProj k)
          ((lift (𝟙 _) (SSet.const y) ≫ l).app _ e)) →
      ∃ x : ((sheavesWithTuples X W).obj I).obj (op n),
        T.obj (op I) ◁ SSet.yonedaEquiv.symm x ≫ ev I = l :=
    fun I n l hl he => by
    obtain ⟨m, hm⟩ := InfinityCat.sectionsAt.exists_lift
      (G := Prestack.dgPoints.algebra (localSystemsWithTuples X W (ULift.down I).carrier) ▷
        NFin.{u + 1}) (t := NFin.pt 1) l
      (hl.trans (congrArg (fst _ _ ≫ ·) (dgPointsMap_base _))) he
    exact ⟨SSet.yonedaEquiv m,
      (congrArg (fun w => _ ◁ w ≫ ev I) (Equiv.symm_apply_apply _ m)).trans hm⟩
  have hcell : ∀ (n : SimplexCategory) (e : (nerve SurjectionIndex.{u}).op.obj (op n))
      (x : (T.obj (op (lastOf e))).obj (op n)),
      (totalDesc toRan).app (op n) (cellEquiv T n ⟨e, x⟩) =
        (leg (lastOf e)).app (op n) x := fun n e x => rfl
  have hq := isCoCartesianFibration_moduleFamilyProj k
  refine isColimitCocone_of_transpose adjP
    (tuplesCone_forgetPullback X W _ _ _ fun I => withTuplesRange_fst X W (ULift.down I).carrier)
    κ h h₀ h₁ hh (restrictionFamily.proj _) (restrictionFamilyCone_proj _)
    (fun e => eq_of_cls_eq_nerve_op e)
    (fun {a b} c c₀ c₁ hc => exists_cls_eq_cls_sectionArrow (α := α) hev hevq hcell hγ hinj hleg
      hsurj hq (fun p hp => isHomotopyEquivalence_restrict_tuplesToRan X (localSystems X W) p hp)
      c c₀ c₁ hc)
    (fun {a b} θ θ' e => homMk_eq_of_cls_sectionArrow_eq (α := α) hev hevq hcell hγ hq
      (fun p hp => isHomotopyEquivalence_restrict_tuplesToRan X (localSystems X W) p hp) θ θ' e)
    hκ hcol

/-- The same for an arrow from a sheaf pulled back along evaluation, as used for the round
trips. -/
theorem isColimitCocone_sectionArrow_ranEvaluation [IsProper X.hom]
    (hcol : HasColimitsOfShape surjectionBase.{u}
      (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    [Quasicategory (restrictionFamily (sheavesWithTuples X W))]
    [Quasicategory ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
    [Quasicategory (Prestack.QCoh (localSystems X W) : SSet.{u + 1})]
    (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩)
    (adjP : InfinityCat.Adjunction P (ObjectProperty.homMk (forgetPullback X W)))
    (d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌)
    (g : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌)
    (θ : Edge ((Prestack.underlyingPullback (ranEvaluation X W)).app _ g)
      ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
        (Prestack.ranSpace X))).app _ d))
    (hθ : (pullbackHo (Prestack.prod.fst (localSystems X W)
        (Prestack.ranSpace X))).IsUniversalArrowTo
      (M := HomotopyCategory.mk _) (N := HomotopyCategory.mk d) (edgeHo θ))
    (h : surjectionBase.{u} ⊗ Δ[1] ⟶ (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    (h₀ : ι₀ ≫ h = ((lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫
        spreadCone X W (spreadRangeAt X W)
          fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective) ≫
      evaluationPullback X W) ≫ P.hom ≫ fst _ surjectionBase.{u})
    (h₁ : ι₁ ≫ h = SSet.const d)
    (hh : cls (g := (lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W) ≫ P.hom ≫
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
        (by simp [ι₁_comp_assoc, reassoc_of% adjP.ι₁_counit]) = cls h h₀ h₁) :
    IsColimitCocone h d := by
  have : Quasicategory (surjectionBase.{u}) := SSet.JoyalHorn.quasicategory_op
  have e : (lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫ spreadCone X W (spreadRangeAt X W)
        fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective) ≫
          evaluationPullback X W =
      lift (SSet.const ((Prestack.underlyingPullback (ranEvaluation X W)).app _ g))
          (𝟙 surjectionBase.{u}) ≫
        tuplesCone X W (fun I => withTuplesRange X W (ULift.down I).carrier)
          fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective := by
    rw [Category.assoc, spreadCone_evaluationPullback X W (spreadRangeAt X W) _
      (fun I => withTuplesRange X W (ULift.down I).carrier)
      (fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective) (ranEvaluation X W)
      fun I => restrictToTuple_spreadRange X W (ULift.down I).carrier, lift_whiskerRight_assoc,
      const_comp]
  have e' := congrArg (· ≫ P.hom ≫ fst _ surjectionBase.{u}) e
  exact isColimitCocone_of_isUniversalArrowTo_ran X W hcol P adjP θ hθ h (h₀.trans e') h₁
    (cls_comp_congr_eq e' rfl rfl rfl rfl rfl hh)

end LanglandsSpectral

end
