/-
The crossings of a pair of legs and one leg.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegMoves

/-!
# Crossings of composite objects

A crossing of a product of two factors over one factor, or of one factor over a product, is the
product of the two crossings of the factors.

## Main results

* `FurtherTheory.FockRosly.crossingOp_tensor_left`, `crossingOp_tensor_right`: a pair and one
  factor.
* `FurtherTheory.FockRosly.front_crossingOp_tensor`, `onSecond_crossingOp_tensor`: the same with
  another factor aside.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

section Modules

variable {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- A map of the second slot of a pair and the factor that passes it, on the pair. -/
def onSecond (k : Module.End R (D ⊗[R] A)) : Module.End R ((C ⊗[R] D) ⊗[R] A) :=
  (TensorProduct.assoc R C D A).symm.toLinearMap ∘ₗ k.lTensor C ∘ₗ
    (TensorProduct.assoc R C D A).toLinearMap

/-- A map of the first slot of a pair and the factor that passes it, on the pair. -/
def onFirst (k : Module.End R (C ⊗[R] A)) : Module.End R ((C ⊗[R] D) ⊗[R] A) :=
  (TensorProduct.assoc R C D A).symm.toLinearMap ∘ₗ past D k ∘ₗ
    (TensorProduct.assoc R C D A).toLinearMap

/-- The middle slots, seen as the second of the pair and the first of two factors that pass it. -/
theorem front_onSecond (k : Module.End R (D ⊗[R] A)) :
    front B (onSecond (C := C) k) = slot21 k := by
  refine TensorProduct.ext_fourfold' fun c d a b => ?_
  simp only [front_tmul, onSecond, slot21, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul,
    LinearMap.lTensor_tmul, LinearEquiv.trans_apply, congr_tmul, comm_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
  induction k (d ⊗ₜ[R] a) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, add_tmul, map_add, hx, hy]
  | tmul x y => simp

/-- The first slots, seen as the first of the pair and the first of two factors that pass it. -/
theorem front_onFirst (k : Module.End R (C ⊗[R] A)) :
    front B (onFirst (D := D) k) = slot11 k := by
  refine TensorProduct.ext_fourfold' fun c d a b => ?_
  simp only [front_tmul, onFirst, slot11, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul,
    past_tmul, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
  induction k (c ⊗ₜ[R] a) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, add_tmul, map_add, hx, hy]
  | tmul x y => simp

/-- The second slots, seen as the second of the pair and the last of two factors that pass it. -/
theorem past_onSecond (k : Module.End R (D ⊗[R] B)) :
    past A (onSecond (C := C) k) = slot22 k := by
  refine TensorProduct.ext_fourfold' fun c d a b => ?_
  simp only [past_tmul, onSecond, slot22, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul,
    tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul]
  induction k (d ⊗ₜ[R] b) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul x y => simp

/-- The outer slots, seen as the first of the pair and the last of two factors that pass it. -/
theorem past_onFirst (k : Module.End R (C ⊗[R] B)) :
    past A (onFirst (D := D) k) = slot12 k := by
  refine TensorProduct.ext_fourfold' fun c d a b => ?_
  simp only [past_tmul, onFirst, slot12, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul,
    LinearEquiv.trans_apply, congr_tmul, comm_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul]
  induction k (c ⊗ₜ[R] b) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul x y => simp

/-- Maps of the first two slots compose. -/
theorem front_comp_front (f g : Module.End R (C ⊗[R] A)) :
    front B f ∘ₗ front B g = front B (f ∘ₗ g) := by
  refine LinearMap.ext fun z => ?_
  simp [front, LinearMap.rTensor_comp]

theorem onSecond_comp_onSecond (f g : Module.End R (D ⊗[R] A)) :
    onSecond (C := C) f ∘ₗ onSecond g = onSecond (f ∘ₗ g) := by
  refine LinearMap.ext fun z => ?_
  simp [onSecond, LinearMap.lTensor_comp]

/-- The middle slots, seen as two factors of which the first stands aside. -/
theorem onSecond_front (k : Module.End R (D ⊗[R] A)) :
    onSecond (C := C) (front B k) = slot21 k := by
  refine TensorProduct.ext_fourfold' fun c d a b => ?_
  simp only [onSecond, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul, LinearMap.lTensor_tmul,
    front_tmul, slot21, LinearEquiv.trans_apply, congr_tmul, comm_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul]
  induction k (d ⊗ₜ[R] a) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, add_tmul, map_add, hx, hy]
  | tmul x y => simp

/-- The second slots, seen as two factors of which the first stands aside. -/
theorem onSecond_past (k : Module.End R (D ⊗[R] B)) :
    onSecond (C := C) (past A k) = slot22 k := by
  refine TensorProduct.ext_fourfold' fun c d a b => ?_
  simp only [onSecond, LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul, LinearMap.lTensor_tmul,
    past_tmul, slot22, tensorTensorTensorComm_tmul]
  induction k (d ⊗ₜ[R] b) using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul x y => simp

end Modules

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  (X X' Y Y' : HadicWeightRep Λ B α)

/-- The inverse crossing undoes the crossing. -/
theorem crossInv_comp_crossingOp : crossInv X Y ∘ₗ crossingOp X Y = LinearMap.id :=
  LinearMap.ext fun z => crossInv_crossingOp X Y z

/-- One factor over a pair: over the first, then over the second. -/
theorem crossingOp_tensor_right :
    crossingOp X (Y ⊗ Y') = onSecond (crossingOp X Y') ∘ₗ onFirst (crossingOp X Y) := by
  refine LinearMap.ext fun z => ?_
  let a := TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M X.M
  let u := (crossingOp X Y').lTensor Y.M (past Y'.M (crossingOp X Y) (a z))
  have hp : past Y'.M (crossInv X Y) ∘ₗ past Y'.M (crossingOp X Y) = LinearMap.id := by
    rw [past_comp_past, crossInv_comp_crossingOp X Y, past_id]
  have h : crossInv X (Y ⊗ Y') (a.symm u) = z :=
    (crossInv_tensor_right X Y Y' u).trans <| by
      simp only [u, ← LinearMap.lTensor_comp_apply]
      rw [crossInv_comp_crossingOp X Y', LinearMap.lTensor_id, LinearMap.id_apply]
      exact (congrArg a.symm (LinearMap.congr_fun hp (a z))).trans (a.symm_apply_apply z)
  have e : a.symm u = (onSecond (crossingOp X Y') ∘ₗ onFirst (crossingOp X Y)) z :=
    congrArg (fun w => a.symm ((crossingOp X Y').lTensor Y.M w)) (a.apply_symm_apply _).symm
  exact ((congrArg (crossingOp X (Y ⊗ Y')) h).symm.trans
    (crossingOp_crossInv X (Y ⊗ Y') _)).trans e

/-- A pair over one factor: the second over it, then the first. -/
theorem crossingOp_tensor_left :
    crossingOp (X ⊗ X') Y = front X'.M (crossingOp X Y) ∘ₗ past X.M (crossingOp X' Y) := by
  refine LinearMap.ext fun z => ?_
  let u := front X'.M (crossingOp X Y) (past X.M (crossingOp X' Y) z)
  have hf : front X'.M (crossInv X Y) ∘ₗ front X'.M (crossingOp X Y) = LinearMap.id := by
    rw [front_comp_front, crossInv_comp_crossingOp X Y, front_id]
  have hp : past X.M (crossInv X' Y) ∘ₗ past X.M (crossingOp X' Y) = LinearMap.id := by
    rw [past_comp_past, crossInv_comp_crossingOp X' Y, past_id]
  have h : crossInv (X ⊗ X') Y u = z :=
    (crossInv_tensor_left X Y X' u).trans
      ((congrArg (past X.M (crossInv X' Y)) (LinearMap.congr_fun hf _)).trans
        (LinearMap.congr_fun hp z))
  exact (congrArg (crossingOp (X ⊗ X') Y) h).symm.trans (crossingOp_crossInv (X ⊗ X') Y u)

/-- One factor over a pair, with another factor aside. -/
theorem front_crossingOp_tensor :
    front X'.M (crossingOp X (Y ⊗ Y')) =
      slot21 (crossingOp X Y') * slot11 (crossingOp X Y) :=
  (congrArg (front X'.M) (crossingOp_tensor_right X Y Y')).trans <|
    (front_comp_front (B := X'.M) (onSecond (C := Y.M) (crossingOp X Y'))
      (onFirst (D := Y'.M) (crossingOp X Y))).symm.trans
        (congrArg₂ (· ∘ₗ ·) (front_onSecond _) (front_onFirst _))

/-- A pair over one factor, with another factor aside. -/
theorem onSecond_crossingOp_tensor :
    onSecond (C := Y.M) (crossingOp (X ⊗ X') Y') =
      slot21 (crossingOp X Y') * slot22 (crossingOp X' Y') :=
  (congrArg onSecond (crossingOp_tensor_left X X' Y')).trans <|
    (onSecond_comp_onSecond (C := Y.M) (front X'.M (crossingOp X Y'))
      (past X.M (crossingOp X' Y'))).symm.trans
        (congrArg₂ (· ∘ₗ ·) (onSecond_front _) (onSecond_past _))

end FurtherTheory.FockRosly
