/-
The twist of the weight representations of the h-adic quantum group.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleCrossing
import Canon.Lemmas.FurtherTheory.HadicRep.Dual
import Canon.Lemmas.FurtherNotions.FockRosly.Pivot
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# The twist of the weight representations

The dual of a weight representation of the h-adic quantum group is a right dual, and the weight
representations with their pivotal structure are a pivotal category. So every braiding on them has
a twist.

## Main definitions

* `FurtherNotions.pivotal hf`: the weight representations as a pivotal category.
* `FurtherNotions.dualTensor W W'`: the product of two linear forms, as a morphism to the dual of the
  tensor product.

## Main results

* `FurtherNotions.exists_isTwist`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep FurtherTheory

noncomputable section

namespace FurtherNotions

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The coevaluation of the dual. -/
def coevaluation (W : HadicWeightRep Λ B α) : 𝟙_ (HadicWeightRep Λ B α) ⟶ W ⊗ dual W :=
  let c : (W.tensorObj (dual W)).M := HadicRep.coev W
  have h (g : 𝔥 ⊕ ι ⊕ ι) : LinearMap.toSpanSingleton ℂ⟦X⟧ _ c ∘ₗ 0 =
      generatorOp (W.tensorObj (dual W)) g ∘ₗ LinearMap.toSpanSingleton ℂ⟦X⟧ _ c := by
    have hc : generatorOp (W.tensorObj (dual W)) g c = 0 := HadicRep.generatorOp_coev W g
    rw [LinearMap.comp_toSpanSingleton, hc, LinearMap.comp_zero, LinearMap.toSpanSingleton_zero]
  ⟨LinearMap.toSpanSingleton ℂ⟦X⟧ _ c, fun x => h (.inl x), fun i => h (.inr (.inl i)),
    fun i => h (.inr (.inr i))⟩

/-- The dual of a weight representation is a right dual. -/
instance exactPairing (W : HadicWeightRep Λ B α) : ExactPairing W (dual W) where
  coevaluation' := coevaluation W
  evaluation' := evaluation W
  coevaluation_evaluation' := Hom.ext <| congrArg HadicRep.Hom.hom
    (ExactPairing.coevaluation_evaluation (HadicRep.ofRep W) (HadicRep.ofRep (dual W)))
  evaluation_coevaluation' := Hom.ext <| congrArg HadicRep.Hom.hom
    (ExactPairing.evaluation_coevaluation (HadicRep.ofRep W) (HadicRep.ofRep (dual W)))

instance : RightRigidCategory (HadicWeightRep Λ B α) where
  rightDual W := ⟨dual W⟩

variable {W W' : HadicWeightRep Λ B α}

/-- The mate of a morphism is its transpose. -/
theorem rightAdjointMate_apply (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    (show Module.Dual ℂ⟦X⟧ W.M from gᘁ.hom φ) v = φ (g.hom v) :=
  LinearMap.congr_fun (congrArg Hom.hom (rightAdjointMate_comp_evaluation g)) (φ ⊗ₜ[ℂ⟦X⟧] v)

/-- The evaluation of a tensor product. -/
theorem evaluation_tensor {C : Type*} [Category C] [MonoidalCategory C] (X X' Y Y' : C)
    [ExactPairing X X'] [ExactPairing Y Y'] : ε_ (X ⊗ Y) (Y' ⊗ X') = (α_ Y' X' (X ⊗ Y)).hom ≫
      Y' ◁ (α_ X' X Y).inv ≫ Y' ◁ ε_ X X' ▷ Y ≫ Y' ◁ (λ_ Y).hom ≫ ε_ Y Y' := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

variable (W W') in
/-- The product of two linear forms, as a morphism to the dual of the tensor product. -/
def dualTensor : dual W' ⊗ dual W ⟶ dual (W ⊗ W') :=
  (rightDualTensorIso W W').inv

theorem dualTensor_apply (y : (dual W' ⊗ dual W).M) :
    (dualTensor W W').hom y = FockRosly.tensorForm W' W y := by
  refine LinearMap.ext fun (t : (W ⊗ W').M) => ?_
  have h := PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (ExactPairing.tensor (X₁ := W) (X₂ := W') (Y₁ := dual W) (Y₂ := dual W'))
    (HasRightDual.exact (X := W ⊗ W'))
  rw [evaluation_tensor] at h
  exact (LinearMap.congr_fun (congrArg Hom.hom h) (y ⊗ₜ[ℂ⟦X⟧] t)).trans
    (FockRosly.nested_apply y t)

variable (f : Module.Dual ℂ (Module.Dual ℂ 𝔥))

theorem weightTwist_neg (v : W.M) : weightTwist (-f) W (weightTwist f W v) = v := by
  refine LinearMap.congr_fun (f := weightTwist (-f) W ∘ₗ weightTwist f W) (g := LinearMap.id)
    (ext_of_iSup_weightSpace W.iSup_weightSpace fun l v hv => ?_) v
  rw [LinearMap.comp_apply, weightTwist_apply f hv, map_smul, weightTwist_apply (-f) hv, smul_smul,
    ← Units.val_mul, ← hadicPow_add, LinearMap.neg_apply, add_neg_cancel, hadicPow_zero,
    Units.val_one, one_smul, LinearMap.id_apply]

variable {f} (hf : ∀ i, f (α i) = B (α i) (α i))

/-- The pivotal structure is an isomorphism. -/
def pivotIso (W : HadicWeightRep Λ B α) : W ≅ dual (dual W) :=
  isoOfLinearEquiv (LinearEquiv.ofBijective (pivot hf W).hom
    ((Module.bijective_dual_eval ℂ⟦X⟧ W.M).comp ⟨Function.LeftInverse.injective (weightTwist_neg f),
      fun v => ⟨weightTwist (-f) W v, by simpa using weightTwist_neg (-f) v⟩⟩))
    (pivot hf W).comm_H (pivot hf W).comm_E (pivot hf W).comm_F

/-- The weight representations are a pivotal category. -/
@[reducible]
def pivotal : PivotalCategoryB (HadicWeightRep Λ B α) :=
  .ofLeftDualPairings (fun W => @exactPairingCongrRight _ _ _ (dual W) W (dual (dual W)) _
      (pivotIso hf W))
    (fun {X Y} g => Hom.ext <| TensorProduct.ext' fun v (φ : Module.Dual ℂ⟦X⟧ Y.M) => by
      have h := rightAdjointMate_apply g φ (weightTwist f X v)
      have h' := congrArg φ (hom_weightTwist f g v)
      exact (h.trans h').symm)
    (fun X Y => by
      let p (W : HadicWeightRep Λ B α) := @exactPairingCongrRight _ _ _ (dual W) W
        (dual (dual W)) _ (pivotIso hf W)
      have h := @evaluation_tensor _ _ _ (dual Y) Y (dual X) X (p Y) (p X)
      refine Eq.trans (Hom.ext ?_) h.symm
      refine TensorProduct.ext_fourfold' fun x y (ψ : Module.Dual ℂ⟦X⟧ Y.M)
        (φ : Module.Dual ℂ⟦X⟧ X.M) => ?_
      have h₁ := dualTensor_apply (W := X) (W' := Y) (ψ ⊗ₜ[ℂ⟦X⟧] φ)
      refine (congrArg₂ (fun (χ : Module.Dual ℂ⟦X⟧ (X ⊗ Y).M) u => χ u) h₁
        (weightTwist_tmul f x y)).trans ?_
      exact mul_comm (φ (weightTwist f X x)) (ψ (weightTwist f Y y)))

variable (Λ B α) in
/-- **Every braiding of the weight representations has a twist.** -/
theorem exists_isTwist [BraidedCategory (HadicWeightRep Λ B α)] :
    ∃ θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α), TensorCat.IsTwist θ := by
  obtain ⟨f, hf⟩ := exists_rootNorm B α
  let _ : PivotalCategoryB (HadicWeightRep Λ B α) := pivotal hf
  exact ⟨_, TensorCat.isTwist_pivotalTwist _⟩

end FurtherNotions
