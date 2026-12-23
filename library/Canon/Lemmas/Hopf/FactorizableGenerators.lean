/-
R-matrices whose monodromy generates the algebra.
-/
import Canon.Lemmas.Hopf.DrinfeldMapTrace

/-!
# Factorizability from generators

For a universal R-matrix `R` of a Hopf algebra `A` of finite dimension over a field let
`D f = (id ⊗ f)(R₂₁ R)`, for the linear forms `f` on `A`. If the elements `D f` generate the algebra
`A` then `R` is factorizable, that is, `D` is bijective.

## Main result

* `Hopf.IsUniversalRMatrix.isFactorizable_of_adjoin`
-/

open TensorProduct Coalgebra HopfAlgebra

namespace Hopf

variable {k A : Type*}

section

variable [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The product of `A ⊗ Aᵒᵖ`: it sends `(x ⊗ y) ⊗ (a ⊗ b)` to `x a ⊗ b y`. -/
private noncomputable def opMul : (A ⊗[k] A) ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
  TensorProduct.map (LinearMap.mul' k A)
    (LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k A A A A).toLinearMap

private theorem opMul_tmul (x y a b : A) :
    opMul ((x ⊗ₜ[k] y) ⊗ₜ[k] (a ⊗ₜ[k] b)) = (x * a) ⊗ₜ[k] (b * y) := rfl

private theorem opMul_assoc (X Y Z : A ⊗[k] A) :
    opMul (opMul (X ⊗ₜ[k] Y) ⊗ₜ[k] Z) = opMul (X ⊗ₜ[k] opMul (Y ⊗ₜ[k] Z)) := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul x x' =>
    induction Y with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
    | tmul y y' =>
      induction Z with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul z z' => simp only [opMul_tmul, mul_assoc]

private theorem opMul_one (X : A ⊗[k] A) : opMul (X ⊗ₜ[k] 1) = X := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul x y => rw [Algebra.TensorProduct.one_def, opMul_tmul, mul_one, one_mul]

variable {R : A ⊗[k] A}

/-- `R₂₁` is invertible in `A ⊗ Aᵒᵖ`. -/
private theorem opMul_comm_antipode (hR : IsUniversalRMatrix k R) :
    opMul (TensorProduct.comm k A A R ⊗ₜ[k]
      (antipode k).rTensor A (TensorProduct.comm k A A R)) = 1 := by
  let m : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A := (TensorProduct.comm k A A).toLinearMap ∘ₗ
    (LinearMap.mul' k A ∘ₗ (antipode k).lTensor A).lTensor A ∘ₗ
      (TensorProduct.assoc k A A A).toLinearMap
  have h1 (X Y : A ⊗[k] A) : m (leg13 k X * leg12 k Y) = opMul (TensorProduct.comm k A A Y ⊗ₜ[k]
      (antipode k).rTensor A (TensorProduct.comm k A A X)) := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, tmul_add, hx, hy]
    | tmul x x' =>
      induction Y with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, add_tmul, hx, hy]
      | tmul y y' => simp [m, opMul_tmul]
  have h2 (X : A ⊗[k] A) : m ((TensorProduct.assoc k A A A).symm
      ((comul (R := k) (A := A)).lTensor A X)) = 1 ⊗ₜ[k] counitRight k A X := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul x y => simp [m, Algebra.algebraMap_eq_smul_one]
  rw [← h1, ← hR.comul_snd, h2, hR.counitRight_eq_one]
  rfl

/-- **The fusion of the monodromy**: `T₁₂ R₃₂ T₁₃ = (id ⊗ Δ)(T) R₃₂` for `T = R₂₁ R`. -/
private theorem leg12_mul_leg23_mul_leg13 (hR : IsUniversalRMatrix k R) :
    leg12 k (TensorProduct.comm k A A R * R) * leg23 k (TensorProduct.comm k A A R) *
        leg13 k (TensorProduct.comm k A A R * R) =
      comulSnd k A (TensorProduct.comm k A A R * R) * leg23 k (TensorProduct.comm k A A R) := by
  obtain ⟨T, hT⟩ : ∃ T, T = TensorProduct.comm k A A R * R := ⟨_, rfl⟩
  rw [← hT]
  have h1 (X : A ⊗[k] A) : leg12 k T * comulFst k A X = comulFst k A X * leg12 k T := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | tmul x y =>
      simp only [comulFst_apply, LinearMap.rTensor_tmul, leg12_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [hT, hR.comm_mul_mul_comul]
  let σ := (swapFst k A).comp (rotRight k A)
  have h12 (X : A ⊗[k] A) : σ (leg12 k X) = leg13 k X := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h13 (X : A ⊗[k] A) : σ (leg13 k X) = leg12 k X := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h23 (X : A ⊗[k] A) : σ (leg23 k X) = leg23 k (TensorProduct.comm k A A X) := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h2 := congrArg σ (h1 R)
  rw [comulFst_apply, hR.comul_fst, map_mul, map_mul, map_mul, map_mul, h12, h13, h23] at h2
  have h3 := hR.comulSnd_monodromy
  rw [← hT] at h3
  rw [h3, mul_assoc _ (leg12 k R), mul_assoc _ (leg13 k T), h2, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← hT]

/-- The contraction of the first leg. -/
private noncomputable def contractFst (f : A →ₗ[k] k) : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (TensorProduct.lid k (A ⊗[k] A)).toLinearMap ∘ₗ f.rTensor (A ⊗[k] A) ∘ₗ
    (TensorProduct.assoc k A A A).toLinearMap

private theorem contractFst_tmul (f : A →ₗ[k] k) (x y z : A) :
    contractFst f ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = f x • (y ⊗ₜ[k] z) := by
  simp [contractFst]

private theorem contractFst_comulSnd_mul (f : A →ₗ[k] k) (X Y : A ⊗[k] A) :
    contractFst f (comulSnd k A X * leg23 k Y) =
      comul (R := k) (TensorProduct.lid k A (f.rTensor A X)) * Y := by
  have h (x : A) (Z : A ⊗[k] A) : contractFst f
      ((TensorProduct.assoc k A A A).symm (x ⊗ₜ[k] Z) * leg23 k Y) = f x • (Z * Y) := by
    induction Z with
    | zero => simp
    | add z z' hz hz' => simp only [tmul_add, map_add, add_mul, hz, hz', smul_add]
    | tmul z z' =>
      induction Y with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, mul_add, hy, hy', smul_add]
      | tmul y y' => simp [contractFst_tmul]
  induction X with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul x y =>
    rw [comulSnd_apply, LinearMap.lTensor_tmul, h]
    simp

private theorem contractFst_leg12_mul (f : A →ₗ[k] k) (X Y Z : A ⊗[k] A) :
    contractFst f (leg12 k X * leg23 k Y * leg13 k Z) =
      opMul (contractFst f (leg12 k X * leg13 k Z) ⊗ₜ[k] Y) := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, add_tmul, hx, hy]
  | tmul x x' =>
    induction Y with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, mul_add, tmul_add, hx, hy]
    | tmul y y' =>
      induction Z with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, add_tmul, hx, hy]
      | tmul z z' =>
        simp [contractFst_tmul, ← smul_tmul', opMul_tmul]

/-- The linear forms that the first leg of the monodromy `T` kills are stable under multiplication
by its contractions. -/
private theorem lid_rTensor_mul_eq_zero (hR : IsUniversalRMatrix k R) {f : A →ₗ[k] k}
    (hf : TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) = 0)
    (g : A →ₗ[k] k) : TensorProduct.lid k A ((f ∘ₗ LinearMap.mul k A
      (contractSnd k (TensorProduct.comm k A A R * R) g)).rTensor A
        (TensorProduct.comm k A A R * R)) = 0 := by
  have h1 := congrArg (contractFst f) (leg12_mul_leg23_mul_leg13 hR)
  rw [contractFst_comulSnd_mul, hf, map_zero, zero_mul, contractFst_leg12_mul] at h1
  have h2 := congrArg (fun X => opMul (X ⊗ₜ[k]
    (antipode k).rTensor A (TensorProduct.comm k A A R))) h1
  simp only [opMul_assoc, opMul_comm_antipode hR, opMul_one, zero_tmul, map_zero] at h2
  have h3 (X Y : A ⊗[k] A) : TensorProduct.lid k A ((f ∘ₗ LinearMap.mul k A
      (contractSnd k X g)).rTensor A Y) =
        TensorProduct.lid k A (g.rTensor A (contractFst f (leg12 k X * leg13 k Y))) := by
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.comp_add,
        LinearMap.rTensor_add, add_mul, hx, hy]
    | tmul x x' =>
      induction Y with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul y y' => simp [contractFst_tmul, smul_smul, mul_comm]
  rw [h3, h2]
  simp

end

/-- **An R-matrix is factorizable** if the contractions of its monodromy generate the algebra. -/
theorem IsUniversalRMatrix.isFactorizable_of_adjoin [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (h : Algebra.adjoin k (Set.range (contractSnd k (TensorProduct.comm k A A R * R))) = ⊤) :
    IsFactorizable k R := by
  obtain ⟨T, hT⟩ : ∃ T, T = TensorProduct.comm k A A R * R := ⟨_, rfl⟩
  have hf0 := hR.contractSnd_monodromy_counit
  have hmul {f : A →ₗ[k] k} := lid_rTensor_mul_eq_zero hR (f := f)
  rw [← hT] at h hf0 hmul
  let D' : Module.Dual k A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ
    (LinearMap.applyₗ T) ∘ₗ LinearMap.rTensorHom A
  have hD (f g : Module.Dual k A) : f (contractSnd k T g) = g (D' f) := by
    have h1 (X : A ⊗[k] A) : f (contractSnd k X g) = g (TensorProduct.lid k A (f.rTensor A X)) := by
      induction X with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul x y => simp [mul_comm]
    exact h1 T
  have hinj : Function.Injective D' := (injective_iff_map_eq_zero D').2 fun f hf => by
    have h1 (y : A) : ∀ f, D' f = 0 → D' (f ∘ₗ LinearMap.mul k A y) = 0 := by
      have hy : y ∈ Algebra.adjoin k (Set.range (contractSnd k T)) := h ▸ Algebra.mem_top
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨g, rfl⟩ := hy
        exact fun f hf => hmul hf g
      | algebraMap r =>
        intro f hf
        rw [show f ∘ₗ LinearMap.mul k A (algebraMap k A r) = r • f from
          LinearMap.ext fun y => by simp [Algebra.algebraMap_eq_smul_one], map_smul, hf, smul_zero]
      | add y z _ _ hy hz =>
        intro f hf
        rw [map_add, LinearMap.comp_add, map_add, hy f hf, hz f hf, add_zero]
      | mul y z _ _ hy hz =>
        intro f hf
        rw [show f ∘ₗ LinearMap.mul k A (y * z) = (f ∘ₗ LinearMap.mul k A y) ∘ₗ LinearMap.mul k A z
          from LinearMap.ext fun x => by simp [mul_assoc]]
        exact hz _ (hy f hf)
    refine LinearMap.ext fun y => ?_
    have h2 := hD (f ∘ₗ LinearMap.mul k A y) (counit (R := k) (A := A))
    rw [hf0, h1 y f hf, map_zero] at h2
    simpa using h2
  have hsurj : Function.Surjective D' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq).1 hinj
  have hinj' : Function.Injective (contractSnd k T) := (injective_iff_map_eq_zero _).2 fun g hg =>
    LinearMap.ext fun y => by
      obtain ⟨f, rfl⟩ := hsurj y
      rw [← hD, hg, map_zero]
      rfl
  exact ⟨hR, hT ▸ ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).1 hinj'⟩⟩

end Hopf
