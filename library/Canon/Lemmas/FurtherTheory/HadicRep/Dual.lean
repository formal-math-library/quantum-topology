/-
Duals in the category of representations of the h-adic quantum group.
-/
import Canon.Lemmas.FurtherTheory.Evaluation
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding
import Canon.Lemmas.FurtherTheory.HadicRep.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of the representations of the h-adic quantum group

The dual of a weight representation of finite rank is its right dual in the monoidal category of all
representations.

## Main definitions

* `FurtherTheory.HadicRep.exactPairing`: the exact pairing of a weight representation and its dual.
* `FurtherTheory.HadicRep.ofTensorHom`: a morphism on a tensor product of weight representations.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherTheory.HadicRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Dual

variable (W : HadicWeightRep Λ B α)

/-- The element of `W ⊗ W*` that corresponds to the identity of `W`. -/
def coev : W.M ⊗[ℂ⟦X⟧] (dual W).M :=
  (FockRosly.homOfTensor W W).symm LinearMap.id

theorem homOfTensor_coev (w : W.M) : FockRosly.homOfTensor W W (coev W) w = w :=
  LinearMap.congr_fun ((FockRosly.homOfTensor W W).apply_symm_apply LinearMap.id) w

theorem generatorOp_coev (g : 𝔥 ⊕ ι ⊕ ι) : generatorOp (W.tensorObj (dual W)) g (coev W) = 0 := by
  refine (FockRosly.homOfTensor W W).injective (LinearMap.ext fun w => Eq.trans ?_
    (LinearMap.congr_fun (map_zero (FockRosly.homOfTensor W W)) w).symm)
  obtain x | i | i := g
  · refine (FockRosly.homOfTensor_H (coev W) w x).trans ?_
    rw [homOfTensor_coev, homOfTensor_coev, sub_self]
    rfl
  · refine (FockRosly.homOfTensor_E (coev W) w i).trans ?_
    rw [homOfTensor_coev, homOfTensor_coev, sub_self]
    rfl
  · refine (FockRosly.homOfTensor_F (coev W) w i).trans ?_
    have h : W.K (-α i) (W.K (α i) (W.F i w)) = W.F i w := by
      simpa using FurtherTheory.K_neg_apply W (-α i) (W.F i w)
    rw [homOfTensor_coev, homOfTensor_coev, h, sub_self]
    rfl

end Dual

theorem entry_ofRep (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) :
    (ofRep W).entry g i j = generatorMatrix W g i j :=
  LinearMap.ext fun w => entry_apply (ofRep W) (f := LinearMap.id) g i j (fun _ => rfl) w

/-- On a tensor product of weight representations the generators act as on theirs. -/
theorem tensorOp_ofRep (U V : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) :
    tensorOp (ofRep U) (ofRep V) g i j = generatorMatrix (U.tensorObj V) g i j := by
  refine TensorProduct.ext' fun u v => Eq.trans ?_ (generatorMatrix_tensorObj U V g i j u v).symm
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg₂ (fun (S : Module.End ℂ⟦X⟧ U.M) (T : Module.End ℂ⟦X⟧ V.M) => S u ⊗ₜ[ℂ⟦X⟧] T v)
    (entry_ofRep U g i k) (entry_ofRep V g k j)

/-- A morphism on a tensor product of weight representations. -/
def ofTensorHom {U V W : HadicWeightRep Λ B α} (f : U ⊗ V ⟶ W) : ofRep U ⊗ ofRep V ⟶ ofRep W :=
  ⟨f.hom, fun g => by
    have h := intertwines_hom f g 0 1
    rw [generatorMatrix_zero_one, generatorMatrix_zero_one] at h
    refine Eq.trans (congrArg (f.hom ∘ₗ ·) ?_) h
    exact (tensorOp_ofRep U V g 0 1).trans (generatorMatrix_zero_one _ g)⟩

section Pairing

variable (W : HadicWeightRep Λ B α)

/-- The coevaluation of the dual. -/
def coevHom : 𝟙_ (HadicRep Λ B α) ⟶ ofRep W ⊗ ofRep (dual W) :=
  ⟨LinearMap.toSpanSingleton ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] (dual W).M) (coev W), fun g => by
    have h : tensorOp (ofRep W) (ofRep (dual W)) g 0 1 (coev W) = 0 := by
      rw [tensorOp_ofRep, generatorMatrix_zero_one]
      exact generatorOp_coev W g
    refine LinearMap.ext_ring ((zero_smul ℂ⟦X⟧ (coev W)).trans (h.symm.trans ?_))
    exact congrArg (tensorOp (ofRep W) (ofRep (dual W)) g 0 1) (one_smul ℂ⟦X⟧ (coev W)).symm⟩

/-- The evaluation of the dual. -/
def evHom : ofRep (dual W) ⊗ ofRep W ⟶ 𝟙_ (HadicRep Λ B α) :=
  ⟨contractLeft ℂ⟦X⟧ W.M, fun g => by
    have h : (ofRep (HadicWeightRep.trivial Λ B α)).op g = 0 := by
      obtain x | i | i := g <;> rfl
    exact ((ofTensorHom (evaluation W)).comm g).trans
      (congrArg (fun T : Module.End ℂ⟦X⟧ ℂ⟦X⟧ => T ∘ₗ contractLeft ℂ⟦X⟧ W.M) h)⟩

variable {W} in
theorem contract_left (ψ : Module.Dual ℂ⟦X⟧ W.M) (t : W.M ⊗[ℂ⟦X⟧] (dual W).M) :
    TensorProduct.map (contractLeft ℂ⟦X⟧ W.M) LinearMap.id
        ((TensorProduct.assoc ℂ⟦X⟧ (dual W).M W.M (dual W).M).symm (ψ ⊗ₜ[ℂ⟦X⟧] t)) =
      (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (ψ ∘ₗ FockRosly.homOfTensor W W t : Module.Dual ℂ⟦X⟧ W.M) :=
  LinearMap.congr_fun
    (f := TensorProduct.map (contractLeft ℂ⟦X⟧ W.M) LinearMap.id ∘ₗ
      (TensorProduct.assoc ℂ⟦X⟧ (dual W).M W.M (dual W).M).symm.toLinearMap ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ (dual W).M (W.M ⊗[ℂ⟦X⟧] (dual W).M) ψ)
    (g := TensorProduct.mk ℂ⟦X⟧ ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) 1 ∘ₗ
      LinearMap.llcomp ℂ⟦X⟧ W.M W.M ℂ⟦X⟧ ψ ∘ₗ (FockRosly.homOfTensor W W).toLinearMap)
    (TensorProduct.ext' fun w (φ : Module.Dual ℂ⟦X⟧ W.M) => by
      have h : ψ ∘ₗ FockRosly.homOfTensor W W (w ⊗ₜ φ) = ψ w • φ :=
        LinearMap.ext fun x => (map_smul ψ (φ x) w).trans (mul_comm _ _)
      have h' : ψ w ⊗ₜ[ℂ⟦X⟧] φ = (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (ψ w • φ) := by
        rw [← smul_tmul, smul_eq_mul, mul_one]
      exact h'.trans (congrArg ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] ·) h.symm)) t

variable {W} in
theorem contract_right (w : W.M) (t : W.M ⊗[ℂ⟦X⟧] (dual W).M) :
    TensorProduct.map LinearMap.id (contractLeft ℂ⟦X⟧ W.M)
        (TensorProduct.assoc ℂ⟦X⟧ W.M (dual W).M W.M (t ⊗ₜ[ℂ⟦X⟧] w)) =
      FockRosly.homOfTensor W W t w ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) :=
  LinearMap.congr_fun
    (f := TensorProduct.map LinearMap.id (contractLeft ℂ⟦X⟧ W.M) ∘ₗ
      (TensorProduct.assoc ℂ⟦X⟧ W.M (dual W).M W.M).toLinearMap ∘ₗ
        (TensorProduct.mk ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] (dual W).M) W.M).flip w)
    (g := (TensorProduct.mk ℂ⟦X⟧ W.M ℂ⟦X⟧).flip 1 ∘ₗ LinearMap.applyₗ w ∘ₗ
      (FockRosly.homOfTensor W W).toLinearMap)
    (TensorProduct.ext' fun x (φ : Module.Dual ℂ⟦X⟧ W.M) => by
      have h : x ⊗ₜ[ℂ⟦X⟧] φ w = (φ w • x) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) := by
        rw [smul_tmul, smul_eq_mul, mul_one]
      exact h) t

/-- The dual of a weight representation is a right dual. -/
instance exactPairing : ExactPairing (ofRep W) (ofRep (dual W)) where
  coevaluation' := coevHom W
  evaluation' := evHom W
  coevaluation_evaluation' := Hom.ext <| TensorProduct.ext' fun (ψ : Module.Dual ℂ⟦X⟧ W.M)
      (r : ℂ⟦X⟧) => by
    have h : ψ ∘ₗ FockRosly.homOfTensor W W (r • coev W) = r • ψ := LinearMap.ext fun w => by
      rw [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, homOfTensor_coev, map_smul]
      rfl
    exact (contract_left ψ (r • coev W)).trans (congrArg ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] ·) h)
  evaluation_coevaluation' := Hom.ext <| TensorProduct.ext' fun (r : ℂ⟦X⟧) (w : W.M) => by
    have h : FockRosly.homOfTensor W W (r • coev W) w = r • w := by
      rw [map_smul, LinearMap.smul_apply, homOfTensor_coev]
    exact (contract_right w (r • coev W)).trans (congrArg (· ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)) h)

end Pairing

end FurtherTheory.HadicRep
