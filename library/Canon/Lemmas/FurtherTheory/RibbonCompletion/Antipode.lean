/-
The antipode on the legs of the R-matrix of a ribbon structure in a completion.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.DrinfeldOperator
import Canon.Lemmas.QuantumGroup.QuantumDModule.DualContraction

/-!
# The antipode on the legs of the R-matrix in a completion

* `FurtherTheory.RibbonCompletion.untranspose_lPlus_dual_mul`, `mul_untranspose_lPlus_dual`:
  `(S ⊗ id) R` is the inverse of `R`, the first leg read on a module of the class; the dual
  module carries `S`.
* `FurtherTheory.RibbonCompletion.lTensor_antipode_untranspose_lPlus_dual`: `(S ⊗ S) R = R`.
* `FurtherTheory.RibbonCompletion.lTensor_antipode_lMinus_mul`, `lMinus_mul_lTensor_antipode`:
  `(S ⊗ id) R` is the inverse of `R`, the second leg read on a module of the class.
-/

universe u v

open scoped TensorProduct Coalgebra
open QuantumDModule Hopf

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
  (𝓡 : Hopf.RibbonCompletion k U) [𝓡.LOperators] (V : FDRep k U) (hV : 𝓡.category V)

/-- The first leg of a matrix over `U` on the dual space, read on the space itself. -/
abbrev untransposeLeg (W : Type*) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (X : Type*) [Ring X] [Algebra k X] :
    Module.End k (Module.Dual k W) ⊗[k] X →ₗ[k] Module.End k W ⊗[k] X :=
  (untranspose k W).rTensor X

/-- Contracting the product of two legs on `V* ⊗ V` gives the product in `End V ⊗ X`. -/
theorem evContract_rTensor_firstLeg_mul_secondLeg {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (a : Module.End k (Module.Dual k W) ⊗[k] U)
    (b : Module.End k W ⊗[k] U) :
    (evContract k W).rTensor U
        (firstLeg k (Module.Dual k W) W U a * secondLeg k (Module.Dual k W) W U b) =
      untransposeLeg W U a * b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul g y =>
      rw [firstLeg_tmul, secondLeg_tmul]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul]
      have h := evContract_mul_map f g 1
      rw [one_mul, evContract_one, mul_one] at h
      rw [← h]
      refine congrArg (evContract k W · ⊗ₜ[k] (x * y)) (TensorProduct.ext' fun p q => ?_)
      simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

/-- **`(S ⊗ id) R` is a left inverse of `R`**, with the first leg on a module of the class: the
dual module carries the antipode. -/
theorem untranspose_lPlus_dual_mul :
    untransposeLeg V.V U
        (𝓡.lPlus V.dual (𝓡.dual_mem V hV) : Module.End k (Module.Dual k V.V) ⊗[k] U) *
      (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) = 1 := by
  have hI := 𝓡.trivial_mem
  have h := 𝓡.lPlus_natural (V.dual.tensor V) (FDRep.trivial k U)
    (𝓡.tensor_mem _ _ (𝓡.dual_mem V hV) hV) hI (contractLeft k V.V) (isRepHom_contractLeft V.ρ)
  rw [𝓡.lPlus_trivial hI, 𝓡.lPlus_tensor _ _ (𝓡.dual_mem V hV) hV] at h
  let Φ := untranspose k V.V ∘ₗ
    (TensorProduct.lift.equiv (RingHom.id k) (Module.Dual k V.V) V.V k).symm.toLinearMap
  have e : evContract k V.V = Φ ∘ₗ LinearMap.llcomp k _ _ k (contractLeft k V.V) :=
    LinearMap.ext fun _ => rfl
  have h2 := congrArg (Φ.rTensor U) h
  refine (evContract_rTensor_firstLeg_mul_secondLeg _ _).symm.trans ?_
  rw [e, LinearMap.rTensor_comp_apply]
  refine h2.trans ?_
  rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    Algebra.TensorProduct.one_def]
  exact congrArg (· ⊗ₜ[k] (1 : U)) ((LinearMap.congr_fun e 1).symm.trans evContract_one)

/-- **`(S ⊗ id) R = R⁻¹`**, with the first leg on a module of the class. -/
theorem untranspose_lPlus_dual_eq_inv :
    untransposeLeg V.V U
        (𝓡.lPlus V.dual (𝓡.dual_mem V hV) : Module.End k (Module.Dual k V.V) ⊗[k] U) =
      ((𝓡.lPlus V hV)⁻¹ : (Module.End k V.V ⊗[k] U)ˣ) :=
  Units.eq_inv_of_mul_eq_one_right (untranspose_lPlus_dual_mul 𝓡 V hV)

/-- `(S ⊗ id) R` is a right inverse of `R`, with the first leg on a module of the class. -/
theorem mul_untranspose_lPlus_dual :
    (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) * untransposeLeg V.V U
        (𝓡.lPlus V.dual (𝓡.dual_mem V hV) : Module.End k (Module.Dual k V.V) ⊗[k] U) = 1 := by
  rw [untranspose_lPlus_dual_eq_inv 𝓡 V hV, Units.mul_inv]

/-- The antipode, as a homomorphism to the opposite algebra. -/
def antipodeOp : U →ₐ[k] Uᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ HopfAlgebra.antipode k)
    (by simp) (fun x y => MulOpposite.unop_injective (by
      simp [HopfAlgebra.antipode_mul_antidistrib]))

/-- The antipode on the second leg, into matrices over the opposite algebra. -/
abbrev opAntipodeLeg : Module.End k V.V ⊗[k] U →ₐ[k] Module.End k V.V ⊗[k] Uᵐᵒᵖ :=
  Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) antipodeOp

/-- The identification of matrices over `U` with matrices over the opposite algebra. -/
abbrev opLeg : Module.End k V.V ⊗[k] U ≃ₗ[k] Module.End k V.V ⊗[k] Uᵐᵒᵖ :=
  TensorProduct.congr (LinearEquiv.refl k _) (MulOpposite.opLinearEquiv k)

/-- The antipode on the second leg is `id ⊗ S` after the identification with the opposite. -/
theorem opAntipodeLeg_eq (Y : Module.End k V.V ⊗[k] U) :
    opAntipodeLeg V Y = opLeg V ((HopfAlgebra.antipode k).lTensor (Module.End k V.V) Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => simp [antipodeOp]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂` gives `(id ⊗ S) R` times `R` equal to one, the second legs multiplied
in the opposite order. -/
theorem opAntipodeLeg_mul_opLeg :
    opAntipodeLeg V (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) *
      opLeg V (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) = 1 := by
  let Φ : Module.End k V.V ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k V.V ⊗[k] Uᵐᵒᵖ :=
    (opLeg V).toLinearMap ∘ₗ
      (LinearMap.mul' k U ∘ₗ (HopfAlgebra.antipode k).lTensor U).lTensor _
  have h1 : ∀ Y Y', Φ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) Y *
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) Y') =
      opAntipodeLeg V Y * opLeg V Y' := fun Y Y' => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      induction Y' using TensorProduct.induction_on with
      | zero => simp
      | tmul f' b' => simp [Φ, antipodeOp, Algebra.TensorProduct.tmul_mul_tmul]
      | add a a' ha ha' => simp only [map_add, mul_add, ha, ha']
    | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
  have h2 : ∀ Y, Φ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Bialgebra.comulAlgHom k U) Y) =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Algebra.ofId k Uᵐᵒᵖ)
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Bialgebra.counitAlgHom k U) Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      simp [Φ, Algebra.algebraMap_eq_smul_one, Algebra.ofId_apply,
        HopfAlgebra.mul_antipode_lTensor_comul_apply]
    | add a a' ha ha' => simp only [map_add, ha, ha']
  have h := congrArg Φ (𝓡.comul_lPlus V hV)
  rw [h1, h2, map_counit_eq_one (𝓡.lPlus V hV).isUnit (𝓡.comul_lPlus V hV), map_one] at h
  exact h.symm

/-- **`(S ⊗ S) R = R`**, with the first leg on a module of the class. -/
theorem lTensor_antipode_untranspose_lPlus_dual :
    (HopfAlgebra.antipode k).lTensor (Module.End k V.V) (untransposeLeg V.V U
        (𝓡.lPlus V.dual (𝓡.dual_mem V hV) : Module.End k (Module.Dual k V.V) ⊗[k] U)) =
      (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) := by
  apply (opLeg V).injective
  rw [← opAntipodeLeg_eq, ← mul_one (opAntipodeLeg V (untransposeLeg V.V U _)),
    ← opAntipodeLeg_mul_opLeg 𝓡 V hV, ← mul_assoc, ← map_mul, untranspose_lPlus_dual_mul,
    map_one, one_mul]

/-- `(id ⊗ S)` of `R₂₁` times `R₂₁` is one. -/
theorem lTensor_antipode_lMinus_mul :
    (HopfAlgebra.antipode k).lTensor (Module.End k V.V)
        (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) *
      (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) = 1 := by
  let Φ : Module.End k V.V ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k V.V ⊗[k] U :=
    (LinearMap.mul' k U ∘ₗ (HopfAlgebra.antipode k).rTensor U).lTensor _
  have h1 : ∀ Y Y', Φ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) Y *
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) Y') =
      (HopfAlgebra.antipode k).lTensor (Module.End k V.V) Y * Y' := fun Y Y' => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      induction Y' using TensorProduct.induction_on with
      | zero => simp
      | tmul f' b' => simp [Φ, Algebra.TensorProduct.tmul_mul_tmul]
      | add a a' ha ha' => simp only [map_add, mul_add, ha, ha']
    | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
  let ε := Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Bialgebra.counitAlgHom k U)
  have h2 : ∀ Y, Φ (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
        (Bialgebra.comulAlgHom k U) Y) =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Algebra.ofId k U) (ε Y) :=
    fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul f b =>
      simp [Φ, ε, Algebra.algebraMap_eq_smul_one, Algebra.ofId_apply,
        HopfAlgebra.mul_antipode_rTensor_comul_apply]
    | add a a' ha ha' => simp only [map_add, ha, ha']
  have hε : ε (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) = 1 := by
    let e : U ⊗[k] U →ₐ[k] k :=
      (Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k U) (Bialgebra.counitAlgHom k U))
    have e1 : e.comp (Bialgebra.comulAlgHom k U) = Bialgebra.counitAlgHom k U :=
      AlgHom.ext fun x => by
        simp only [e, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
          ← (ℛ k x).eq, map_sum]
        have h2 := congrArg (Coalgebra.counit (R := k))
          (Coalgebra.sum_counit_smul (ℛ k x))
        simp only [map_sum, map_smul, smul_eq_mul] at h2
        simpa using h2
    have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) e)
      (𝓡.comul_lMinus V hV)
    rw [map_mul] at h
    simp only [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, e1] at h
    have e2 : e.comp (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) =
        Bialgebra.counitAlgHom k U := AlgHom.ext fun x => by simp [e]
    have e3 : e.comp (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) =
        Bialgebra.counitAlgHom k U := AlgHom.ext fun x => by simp [e]
    rw [e2, e3] at h
    exact ((𝓡.lMinus V hV).isUnit.map ε).mul_eq_right.mp h.symm
  have h := congrArg Φ (𝓡.comul_lMinus V hV)
  rw [h1, h2, hε, map_one] at h
  exact h.symm

/-- **`(S ⊗ id) R = R⁻¹`**, with the second leg on a module of the class. -/
theorem lTensor_antipode_lMinus_eq_inv :
    (HopfAlgebra.antipode k).lTensor (Module.End k V.V)
        (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) =
      ((𝓡.lMinus V hV)⁻¹ : (Module.End k V.V ⊗[k] U)ˣ) :=
  Units.eq_inv_of_mul_eq_one_right (lTensor_antipode_lMinus_mul 𝓡 V hV)

/-- `R₂₁` times `(id ⊗ S)` of `R₂₁` is one. -/
theorem lMinus_mul_lTensor_antipode :
    (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) *
      (HopfAlgebra.antipode k).lTensor (Module.End k V.V)
        (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) = 1 := by
  rw [lTensor_antipode_lMinus_eq_inv 𝓡 V hV, Units.mul_inv]

end FurtherTheory.RibbonCompletion

end
