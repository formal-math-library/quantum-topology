import Canon.Lemmas.DerivedGeometry.NegatedSheaves.LoopAction
import Canon.Lemmas.FurtherTheory.InfinityCat.TensorFunctorColimits
import Canon.Lemmas.InfinityCat.Operators.TensorLoops

/-!
# Loops on tensor products of sheaves

A loop of dg points over one algebra acts on the values of tuples of sheaves, compatibly with
tensor products.  So the tensor product of a sheaf that the loop negates with one that it fixes is
negated.

## Main results

* `DerivedGeometry.Prestack.isNegatedBy_of_isTensorOf`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CartesianMonoidalCategory
  MonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

variable (Y) in
/-- The tuples of modules at the dg points of `Y` that tuples of sheaves give. -/
def tensorFamily : (dgPoints Y : SSet.{u + 1}) ⊗ (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)

variable (Y) in
/-- The tuples lie over the algebras of the points and the pointed finite sets of the sheaves. -/
theorem tensorFamily_comp_proj : tensorFamily Y ≫ moduleFamilyProj k =
    _ ◁ qcohProj Y ≫ dgPoints.algebra Y ▷ NFin.{u + 1} := by
  have h : ((QCohTensor Y).ι ≫ fst _ _) ≫ (ihom _).map (moduleFamilyProj k) =
      qcohProj Y ≫ MonoidalClosed.curry (dgPoints.algebra Y ▷ NFin.{u + 1}) :=
    (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp _ _)
  rw [tensorFamily, ← MonoidalClosed.uncurry_natural_right, h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

variable {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (ha : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y))

/-- The values of tuples of sheaves along an edge of dg points over one algebra. -/
def tensorLoop :
    (QCohTensor Y : SSet.{u + 1}) ⊗ Δ[1] ⟶ Mod ((dgPoints.algebra Y).app _ y) :=
  Subcomplex.lift (lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ tensorFamily Y)
    (range_le_fibre _ _ _ (by
      have h := tensorFamily_comp_proj Y =≫ fst _ _
      rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, whiskerRight_fst,
        whiskerLeft_fst_assoc] at h
      rw [Category.assoc, h, lift_fst_assoc, Category.assoc, yonedaEquiv_symm_comp_algebra ha,
        SSet.comp_const]))

/-- The values of tuples of sheaves along an edge, in the family of all tuples of modules. -/
theorem tensorLoop_ι : tensorLoop ha ≫ (Mod _).ι =
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ tensorFamily Y :=
  Subcomplex.lift_ι _ _

/-- The values of tuples of sheaves along an edge lie over pointed finite sets. -/
theorem tensorLoop_proj : tensorLoop ha ≫ modProj _ = fst _ _ ≫ qcohProj Y := by
  have h := tensorFamily_comp_proj Y =≫ snd _ _
  rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, whiskerRight_snd,
    whiskerLeft_snd] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorLoop_ι ha)).trans ?_)
  rw [Category.assoc, h, lift_snd_assoc]

/-- The values along an edge start with those at its source. -/
theorem ι₀_tensorLoop (h : (dgPoints Y : SSet.{u + 1}).δ 1 e = y) :
    ι₀ ≫ tensorLoop ha = evaluation Y y := by
  rw [← cancel_mono (Mod _).ι, Category.assoc, tensorLoop_ι, comp_lift_assoc, ι₀_fst,
    ← Category.assoc ι₀, ι₀_snd, SSet.const_comp, yonedaEquiv_symm_app_zero, h]
  exact (Subcomplex.lift_ι _ _).symm

/-- The values along an edge end with those at its target. -/
theorem ι₁_tensorLoop (h : (dgPoints Y : SSet.{u + 1}).δ 0 e = y) :
    ι₁ ≫ tensorLoop ha = evaluation Y y := by
  rw [← cancel_mono (Mod _).ι, Category.assoc, tensorLoop_ι, comp_lift_assoc, ι₁_fst,
    ← Category.assoc ι₁, ι₁_snd, SSet.const_comp, yonedaEquiv_symm_app_one, h]
  exact (Subcomplex.lift_ι _ _).symm

/-- On single sheaves it is the loop of their values. -/
theorem loopEvaluation_ι :
    loopEvaluation ha ≫ (underlying (modProj _)).ι = (QCoh Y).ι ▷ Δ[1] ≫ tensorLoop ha := by
  rw [← cancel_mono (Mod _).ι, Category.assoc, loopEvaluation, toModules_ι, Category.assoc,
    tensorLoop_ι]
  rfl

/-- The modules over a semifree algebra form a cocomplete tensor category whose tensor product
preserves colimits in each variable. -/
theorem exists_isSymmetricMonoidal_modProj (v : (DGAlgebra k) _⦋0⦌) :
    ∃ hv : IsSymmetricMonoidal (modProj v),
      SSet.IsCocomplete.{u} (underlying (modProj v) : SSet.{u + 1}) ∧
        ∀ T, SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, modProj v, hv⟩ T →
          PreservesColimitsInEachVariable.{u} T := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have := quasicategory_moduleCategory R
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have hco : SSet.IsCocomplete.{u} (underlying C.proj : SSet.{u + 1}) :=
    isCocomplete_of_hasColimitsOfShape fun K hK =>
      FurtherTheory.SheafColimits.hasColimitsOfShape_moduleCategory R K hK
  exact ⟨isSymmetricMonoidal_modProj R, hco, fun T hT =>
    FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor C hco
      (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK =>
        ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1
          (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R K hK)).2
            2 i V G hG) hT⟩

/-- **The tensor product of a sheaf that a loop negates with one that it fixes** is negated by the
loop: on `A(y) ⊗ B(y)` it acts by `(-1) ⊗ 1`. -/
theorem isNegatedBy_of_isTensorOf {A B S : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hS : IsTensorOf (qcohProj Y) ![A.1, B.1] S.1) {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})]
    (h₁ : (dgPoints Y : SSet.{u + 1}).δ 1 e = y) (h₀ : (dgPoints Y : SSet.{u + 1}).δ 0 e = y)
    (h : (dgPoints.algebra Y).app _ e = (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ y))
    (hA : IsNegatedBy Y A e) (hB : (loopAction h₁ h₀ h).app (hoObj B) = 𝟙 _) :
    IsNegatedBy Y S e := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hv, hco, hT⟩ := exists_isSymmetricMonoidal_modProj ((dgPoints.algebra Y).app _ y)
  have hst := StableSheaves.isStableCategory_underlying ((dgPoints.algebra Y).app _ y)
  let _ := hoPreadditive hst
  rw [isNegatedBy_iff h₁ h₀ h] at hA ⊢
  exact Operators.hoNatTrans_app_eq_neg_id.{u}
    (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩) (D := ⟨_, modProj _, hv⟩)
    (isSymMonFunctor_evaluation hq Y y) (ι₀_tensorLoop h h₁) (ι₁_tensorLoop h h₀)
    (tensorLoop_proj h) (loopEvaluation_ι h) (ι₀_loopEvaluation h h₁) (ι₁_loopEvaluation h h₀)
    hst hco hT hS hA hB

end DerivedGeometry.Prestack

end
