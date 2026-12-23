/-
First properties of universal R-matrices: counit and antipode identities, the quantum
Yang–Baxter equation, the inverse of the flip, and cocommutativity.
-/
import Canon.Hopf.Quasitriangular
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# First properties of universal R-matrices

Let `R` be a universal R-matrix of a Hopf algebra `A` over a commutative ring `k`, with
coproduct `Δ`, counit `ε` and antipode `S`. This file proves

* `(ε ⊗ id)(R) = 1 = (id ⊗ ε)(R)`;
* `(S ⊗ id)(R)` is the two-sided inverse of `R`, and `(S ⊗ S)(R) = R`;
* the quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`;
* the flip of `R⁻¹` is again a universal R-matrix;
* a commutative Hopf algebra with a universal R-matrix is cocommutative, and `1 ⊗ 1` is a
  universal R-matrix exactly when `A` is cocommutative.

All proofs apply suitable linear or algebra maps to the defining identities; bilinear
identities are checked on pure tensors.
-/

open TensorProduct

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Legs on pure tensors -/

/-- `R₁₂` of a pure tensor. -/
@[simp] theorem leg12_tmul (a b : A) : leg12 k (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : A) := rfl

/-- `R₁₂` is `R ⊗ 1`. -/
theorem leg12_apply (X : A ⊗[k] A) : leg12 k X = X ⊗ₜ[k] (1 : A) := rfl

/-- `R₁₃` of a pure tensor. -/
@[simp] theorem leg13_tmul (a b : A) : leg13 k (a ⊗ₜ[k] b) = (a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b := rfl

/-- `R₂₃` of a pure tensor. -/
@[simp] theorem leg23_tmul (a b : A) : leg23 k (a ⊗ₜ[k] b) = ((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

/-! ### Counit -/

variable (k A) in
/-- The algebra map `a ⊗ b ↦ ε(a) b` from `A ⊗ A` to `A`. -/
noncomputable def counitLeft : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k A))

variable (k A) in
/-- The algebra map `a ⊗ b ↦ ε(b) a` from `A ⊗ A` to `A`. -/
noncomputable def counitRight : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k A))

/-- `counitLeft` on a pure tensor. -/
@[simp] theorem counitLeft_tmul (a b : A) :
    counitLeft k A (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) a • b := rfl

/-- `counitRight` on a pure tensor. -/
@[simp] theorem counitRight_tmul (a b : A) :
    counitRight k A (a ⊗ₜ[k] b) = Coalgebra.counit (R := k) b • a := rfl

/-- `counitLeft` is `(ε ⊗ id)` followed by the identification `k ⊗ A = A`. -/
theorem counitLeft_apply (X : A ⊗[k] A) :
    counitLeft k A X =
      TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- `counitRight` is `(id ⊗ ε)` followed by the identification `A ⊗ k = A`. -/
theorem counitRight_apply (X : A ⊗[k] A) :
    counitRight k A X =
      TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := A)).lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- The counit axiom `(ε ⊗ id) Δ = id`. -/
theorem counitLeft_comul (a : A) : counitLeft k A (Coalgebra.comul (R := k) a) = a := by
  rw [counitLeft_apply, Coalgebra.rTensor_counit_comul]; simp

/-- The counit axiom `(id ⊗ ε) Δ = id`. -/
theorem counitRight_comul (a : A) : counitRight k A (Coalgebra.comul (R := k) a) = a := by
  rw [counitRight_apply, Coalgebra.lTensor_counit_comul]; simp

variable (k A) in
/-- The algebra map `(a ⊗ b) ⊗ c ↦ ε(a) b ⊗ c`. -/
noncomputable def counitFst : (A ⊗[k] A) ⊗[k] A →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.map (counitLeft k A) (AlgHom.id k A)

variable (k A) in
/-- The algebra map `(a ⊗ b) ⊗ c ↦ ε(c) (a ⊗ b)`. -/
noncomputable def counitThd : (A ⊗[k] A) ⊗[k] A →ₐ[k] A ⊗[k] A :=
  (Algebra.TensorProduct.rid k k (A ⊗[k] A)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (A ⊗[k] A)) (Bialgebra.counitAlgHom k A))

/-- `counitFst` on a pure tensor. -/
@[simp] theorem counitFst_tmul (x : A ⊗[k] A) (c : A) :
    counitFst k A (x ⊗ₜ[k] c) = counitLeft k A x ⊗ₜ[k] c := rfl

/-- `counitThd` on a pure tensor. -/
@[simp] theorem counitThd_tmul (x : A ⊗[k] A) (c : A) :
    counitThd k A (x ⊗ₜ[k] c) = Coalgebra.counit (R := k) c • x := rfl

/-- `(ε ⊗ id ⊗ id)(Δ ⊗ id) = id`. -/
theorem counitFst_rTensor_comul (X : A ⊗[k] A) :
    counitFst k A ((Coalgebra.comul (R := k) (A := A)).rTensor A X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp [counitLeft_comul]

/-- `(ε ⊗ id ⊗ id)(X₁₃) = 1 ⊗ (ε ⊗ id)(X)`. -/
theorem counitFst_leg13 (X : A ⊗[k] A) :
    counitFst k A (leg13 k X) = (1 : A) ⊗ₜ[k] counitLeft k A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, tmul_add]
  | tmul a b => simp [smul_tmul]

/-- `(ε ⊗ id ⊗ id)(X₂₃) = X`. -/
theorem counitFst_leg23 (X : A ⊗[k] A) : counitFst k A (leg23 k X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- `(id ⊗ id ⊗ ε)(id ⊗ Δ) = id`. -/
theorem counitThd_assoc_symm_lTensor_comul (X : A ⊗[k] A) :
    counitThd k A ((TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A X)) = X := by
  have key : ∀ (a : A) (Y : A ⊗[k] A),
      counitThd k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] Y)) =
        a ⊗ₜ[k] counitRight k A Y := by
    intro a Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [tmul_add, hx, hy]
    | tmul b c => simp [tmul_smul]
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp [key, counitRight_comul]

/-- `(id ⊗ id ⊗ ε)(X₁₃) = (id ⊗ ε)(X) ⊗ 1`. -/
theorem counitThd_leg13 (X : A ⊗[k] A) :
    counitThd k A (leg13 k X) = counitRight k A X ⊗ₜ[k] (1 : A) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_tmul]
  | tmul a b => simp [smul_tmul']

/-- `(id ⊗ id ⊗ ε)(X₁₂) = X`. -/
theorem counitThd_leg12 (X : A ⊗[k] A) : counitThd k A (leg12 k X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- `(ε ⊗ id)(R) = 1` for a universal R-matrix `R`, in terms of `counitLeft`. -/
theorem IsUniversalRMatrix.counitLeft_eq_one {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    counitLeft k A R = 1 := by
  have h := congrArg (counitFst k A) hR.comul_fst
  rw [counitFst_rTensor_comul, map_mul, counitFst_leg13, counitFst_leg23] at h
  have h1 : (1 : A) ⊗ₜ[k] counitLeft k A R = (1 : A ⊗[k] A) :=
    hR.isUnit.mul_eq_right.mp h.symm
  simpa using congrArg (counitLeft k A) h1

/-- `(id ⊗ ε)(R) = 1` for a universal R-matrix `R`, in terms of `counitRight`. -/
theorem IsUniversalRMatrix.counitRight_eq_one {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    counitRight k A R = 1 := by
  have h := congrArg (counitThd k A) hR.comul_snd
  rw [counitThd_assoc_symm_lTensor_comul, map_mul, counitThd_leg13, counitThd_leg12] at h
  have h1 : counitRight k A R ⊗ₜ[k] (1 : A) = (1 : A ⊗[k] A) :=
    hR.isUnit.mul_eq_right.mp h.symm
  simpa using congrArg (counitRight k A) h1

/-- `(ε ⊗ id)(R) = 1` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.lid_counit_rTensor {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A R) = 1 := by
  rw [← counitLeft_apply, hR.counitLeft_eq_one]

/-- `(id ⊗ ε)(R) = 1` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.rid_counit_lTensor {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := A)).lTensor A R) = 1 := by
  rw [← counitRight_apply, hR.counitRight_eq_one]

/-! ### Antipode -/

variable (k A) in
/-- The linear map `(a ⊗ b) ⊗ c ↦ S(a) b ⊗ c`. -/
noncomputable def antipodeMulFst : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).rTensor A).rTensor A

variable (k A) in
/-- The linear map `(a ⊗ b) ⊗ c ↦ a S(b) ⊗ c`. -/
noncomputable def mulAntipodeFst : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).lTensor A).rTensor A

variable (k A) in
/-- The linear map `(a ⊗ b) ⊗ c ↦ a ⊗ b S(c)`. -/
noncomputable def mulAntipodeSnd : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
  (LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).lTensor A).lTensor A ∘ₗ
    (TensorProduct.assoc k A A A).toLinearMap

/-- `antipodeMulFst` on a pure tensor. -/
@[simp] theorem antipodeMulFst_tmul (a b c : A) :
    antipodeMulFst k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (HopfAlgebra.antipode k a * b) ⊗ₜ[k] c := rfl

/-- `mulAntipodeFst` on a pure tensor. -/
@[simp] theorem mulAntipodeFst_tmul (a b c : A) :
    mulAntipodeFst k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (a * HopfAlgebra.antipode k b) ⊗ₜ[k] c := rfl

/-- `mulAntipodeSnd` on a pure tensor. -/
@[simp] theorem mulAntipodeSnd_tmul (a b c : A) :
    mulAntipodeSnd k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = a ⊗ₜ[k] (b * HopfAlgebra.antipode k c) := rfl

/-- `(μ (S ⊗ id) Δ ⊗ id)(X) = 1 ⊗ (ε ⊗ id)(X)`, by the antipode axiom. -/
theorem antipodeMulFst_rTensor_comul (X : A ⊗[k] A) :
    antipodeMulFst k A ((Coalgebra.comul (R := k) (A := A)).rTensor A X) =
      (1 : A) ⊗ₜ[k] counitLeft k A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, tmul_add]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, antipodeMulFst, LinearMap.comp_apply,
      HopfAlgebra.mul_antipode_rTensor_comul_apply, counitLeft_tmul]
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul]

/-- `(μ (id ⊗ S) Δ ⊗ id)(X) = 1 ⊗ (ε ⊗ id)(X)`, by the antipode axiom. -/
theorem mulAntipodeFst_rTensor_comul (X : A ⊗[k] A) :
    mulAntipodeFst k A ((Coalgebra.comul (R := k) (A := A)).rTensor A X) =
      (1 : A) ⊗ₜ[k] counitLeft k A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, tmul_add]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, mulAntipodeFst, LinearMap.comp_apply,
      HopfAlgebra.mul_antipode_lTensor_comul_apply, counitLeft_tmul]
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul]

/-- `(id ⊗ μ (id ⊗ S) Δ)(X) = (id ⊗ ε)(X) ⊗ 1`, by the antipode axiom. -/
theorem mulAntipodeSnd_assoc_symm_lTensor_comul (X : A ⊗[k] A) :
    mulAntipodeSnd k A ((TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A X)) = counitRight k A X ⊗ₜ[k] (1 : A) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_tmul]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, mulAntipodeSnd, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      HopfAlgebra.mul_antipode_lTensor_comul_apply, counitRight_tmul]
    rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']

/-- `(μ (S ⊗ id) ⊗ id)(X₁₃ Y₂₃) = (S ⊗ id)(X) Y`. -/
theorem antipodeMulFst_leg13_mul_leg23 (X Y : A ⊗[k] A) :
    antipodeMulFst k A (leg13 k X * leg23 k Y) = (HopfAlgebra.antipode k).rTensor A X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, mul_add]
    | tmul c d => simp

/-- `(μ (id ⊗ S) ⊗ id)(X₁₃ Y₂₃) = X (S ⊗ id)(Y)`. -/
theorem mulAntipodeFst_leg13_mul_leg23 (X Y : A ⊗[k] A) :
    mulAntipodeFst k A (leg13 k X * leg23 k Y) = X * (HopfAlgebra.antipode k).rTensor A Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, map_add, mul_add]
    | tmul c d => simp

/-- `(id ⊗ μ (id ⊗ S))(X₁₂ Y₁₃) = X (id ⊗ S)(Y)`. -/
theorem mulAntipodeSnd_leg12_mul_leg13 (X Y : A ⊗[k] A) :
    mulAntipodeSnd k A (leg12 k X * leg13 k Y) = X * (HopfAlgebra.antipode k).lTensor A Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, map_add, hx, hy, map_add, mul_add]
    | tmul c d => simp

/-- `(S ⊗ id)(R) R = 1` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.antipode_rTensor_mul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    (HopfAlgebra.antipode k).rTensor A R * R = 1 := by
  have h := congrArg (antipodeMulFst k A) hR.comul_fst
  rw [antipodeMulFst_rTensor_comul, antipodeMulFst_leg13_mul_leg23, hR.counitLeft_eq_one] at h
  exact h.symm

/-- `R (S ⊗ id)(R) = 1` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.mul_antipode_rTensor {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    R * (HopfAlgebra.antipode k).rTensor A R = 1 := by
  have h := congrArg (mulAntipodeFst k A) hR.comul_fst
  rw [mulAntipodeFst_rTensor_comul, mulAntipodeFst_leg13_mul_leg23, hR.counitLeft_eq_one] at h
  exact h.symm

/-! ### The inverse and `(S ⊗ S)(R) = R` -/

variable (k A) in
/-- The algebra map `id ⊗ Δ`, read in `(A ⊗ A) ⊗ A`: `a ⊗ b ↦ ∑ (a ⊗ b₁) ⊗ b₂`. -/
noncomputable def comulSnd : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  (Algebra.TensorProduct.assoc k k k A A A).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A))

/-- `comulSnd` is `(id ⊗ Δ)` followed by the associator. -/
theorem comulSnd_apply (X : A ⊗[k] A) :
    comulSnd k A X = (TensorProduct.assoc k A A A).symm
      ((Coalgebra.comul (R := k) (A := A)).lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => rfl

variable (k A) in
/-- The algebra map `Δ ⊗ id`: `a ⊗ b ↦ ∑ (a₁ ⊗ a₂) ⊗ b`. -/
noncomputable def comulFst : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A)

/-- `comulFst` is `Δ ⊗ id`. -/
theorem comulFst_apply (X : A ⊗[k] A) :
    comulFst k A X = (Coalgebra.comul (R := k) (A := A)).rTensor A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => rfl

/-- If `R R' = 1 = R' R` for a universal R-matrix `R`, then `(id ⊗ Δ)(R') = R'₁₂ R'₁₃`. -/
theorem IsUniversalRMatrix.comulSnd_inv {R R' : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (h1 : R * R' = 1) (h2 : R' * R = 1) :
    comulSnd k A R' = leg12 k R' * leg13 k R' := by
  have hsnd : comulSnd k A R = leg13 k R * leg12 k R := by
    rw [comulSnd_apply]; exact hR.comul_snd
  have e1 : comulSnd k A R' * comulSnd k A R = 1 := by rw [← map_mul, h2, map_one]
  have e2 : (leg13 k R * leg12 k R) * (leg12 k R' * leg13 k R') = 1 := by
    rw [mul_assoc, ← mul_assoc (leg12 k R), ← map_mul, h1, map_one, one_mul, ← map_mul, h1,
      map_one]
  calc comulSnd k A R' = comulSnd k A R' * ((leg13 k R * leg12 k R) * (leg12 k R' * leg13 k R')) := by
        rw [e2, mul_one]
    _ = (comulSnd k A R' * comulSnd k A R) * (leg12 k R' * leg13 k R') := by
        rw [hsnd, ← mul_assoc]
    _ = leg12 k R' * leg13 k R' := by rw [e1, one_mul]

/-- If `R R' = 1 = R' R` for a universal R-matrix `R`, then `(Δ ⊗ id)(R') = R'₂₃ R'₁₃`. -/
theorem IsUniversalRMatrix.comulFst_inv {R R' : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (h1 : R * R' = 1) (h2 : R' * R = 1) :
    comulFst k A R' = leg23 k R' * leg13 k R' := by
  have hfst : comulFst k A R = leg13 k R * leg23 k R := by
    rw [comulFst_apply]; exact hR.comul_fst
  have e1 : comulFst k A R' * comulFst k A R = 1 := by rw [← map_mul, h2, map_one]
  have e2 : (leg13 k R * leg23 k R) * (leg23 k R' * leg13 k R') = 1 := by
    rw [mul_assoc, ← mul_assoc (leg23 k R), ← map_mul, h1, map_one, one_mul, ← map_mul, h1,
      map_one]
  calc comulFst k A R' = comulFst k A R' * ((leg13 k R * leg23 k R) * (leg23 k R' * leg13 k R')) := by
        rw [e2, mul_one]
    _ = (comulFst k A R' * comulFst k A R) * (leg23 k R' * leg13 k R') := by
        rw [hfst, ← mul_assoc]
    _ = leg23 k R' * leg13 k R' := by rw [e1, one_mul]

/-- `(S ⊗ S)(R) = R` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.map_antipode {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) R = R := by
  have h1 := hR.mul_antipode_rTensor
  have h2 := hR.antipode_rTensor_mul
  have hc : counitRight k A ((HopfAlgebra.antipode k).rTensor A R) = 1 := by
    have := congrArg (counitRight k A) h1
    rwa [map_mul, hR.counitRight_eq_one, one_mul, map_one] at this
  have h := congrArg (mulAntipodeSnd k A) (hR.comulSnd_inv h1 h2)
  rw [comulSnd_apply, mulAntipodeSnd_assoc_symm_lTensor_comul, mulAntipodeSnd_leg12_mul_leg13,
    hc] at h
  have h3 : (HopfAlgebra.antipode k).lTensor A ((HopfAlgebra.antipode k).rTensor A R) = R := by
    calc (HopfAlgebra.antipode k).lTensor A ((HopfAlgebra.antipode k).rTensor A R)
        = (R * (HopfAlgebra.antipode k).rTensor A R) *
            (HopfAlgebra.antipode k).lTensor A ((HopfAlgebra.antipode k).rTensor A R) := by
          rw [h1, one_mul]
      _ = R * ((1 : A) ⊗ₜ[k] (1 : A)) := by rw [mul_assoc, ← h]
      _ = R := by rw [← Algebra.TensorProduct.one_def, mul_one]
  have h4 : TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) R =
      (HopfAlgebra.antipode k).lTensor A ((HopfAlgebra.antipode k).rTensor A R) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
  rw [h4, h3]

/-! ### The quantum Yang–Baxter equation -/

variable (k A) in
/-- The algebra map `(a ⊗ b) ⊗ c ↦ (b ⊗ a) ⊗ c`. -/
noncomputable def swapFst : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).toAlgHom (AlgHom.id k A)

/-- `swapFst` on a pure tensor. -/
@[simp] theorem swapFst_tmul (x : A ⊗[k] A) (c : A) :
    swapFst k A (x ⊗ₜ[k] c) = TensorProduct.comm k A A x ⊗ₜ[k] c := rfl

/-- Swapping the first two factors turns `X₁₃` into `X₂₃`. -/
theorem swapFst_leg13 (X : A ⊗[k] A) : swapFst k A (leg13 k X) = leg23 k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- Swapping the first two factors turns `X₂₃` into `X₁₃`. -/
theorem swapFst_leg23 (X : A ⊗[k] A) : swapFst k A (leg23 k X) = leg13 k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- `R₁₂ (Δ ⊗ id)(X) = (Δᵒᵖ ⊗ id)(X) R₁₂` for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.leg12_mul_rTensor_comul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (X : A ⊗[k] A) :
    leg12 k R * (Coalgebra.comul (R := k) (A := A)).rTensor A X =
      swapFst k A ((Coalgebra.comul (R := k) (A := A)).rTensor A X) * leg12 k R := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, swapFst_tmul, leg12_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hR.mul_comul]

/-- The quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for a universal R-matrix. -/
theorem IsUniversalRMatrix.yangBaxter {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    leg12 k R * leg13 k R * leg23 k R = leg23 k R * leg13 k R * leg12 k R := by
  have h := hR.leg12_mul_rTensor_comul R
  rw [hR.comul_fst, map_mul, swapFst_leg13, swapFst_leg23] at h
  rw [mul_assoc, h]

/-! ### The flip of the inverse -/

variable (k A) in
/-- The algebra map `(a ⊗ b) ⊗ c ↦ (b ⊗ c) ⊗ a`. -/
noncomputable def rotLeft : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  (Algebra.TensorProduct.comm k A (A ⊗[k] A)).toAlgHom.comp
    (Algebra.TensorProduct.assoc k k k A A A).toAlgHom

variable (k A) in
/-- The algebra map `(a ⊗ b) ⊗ c ↦ (c ⊗ a) ⊗ b`. -/
noncomputable def rotRight : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  (Algebra.TensorProduct.assoc k k k A A A).symm.toAlgHom.comp
    (Algebra.TensorProduct.comm k (A ⊗[k] A) A).toAlgHom

/-- `rotLeft` on a pure tensor. -/
@[simp] theorem rotLeft_tmul (a b c : A) :
    rotLeft k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (b ⊗ₜ[k] c) ⊗ₜ[k] a := rfl

/-- `rotRight` on a pure tensor. -/
@[simp] theorem rotRight_tmul (a b c : A) :
    rotRight k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (c ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

/-- `rotLeft` moves the first factor of `a ⊗ (b ⊗ c)` to the end. -/
theorem rotLeft_assoc_symm_tmul (a : A) (Y : A ⊗[k] A) :
    rotLeft k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] Y)) = Y ⊗ₜ[k] a := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [tmul_add, add_tmul, hx, hy]
  | tmul b c => simp

/-- `rotRight` moves the last factor of `(a ⊗ b) ⊗ c` to the front. -/
theorem rotRight_tmul' (Y : A ⊗[k] A) (c : A) :
    rotRight k A (Y ⊗ₜ[k] c) = (TensorProduct.assoc k A A A).symm (c ⊗ₜ[k] Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [tmul_add, add_tmul, hx, hy]
  | tmul a b => simp

/-- Rotating `(id ⊗ Δ)(X)` gives `(Δ ⊗ id)` of the flip of `X`. -/
theorem rotLeft_comulSnd (X : A ⊗[k] A) :
    rotLeft k A (comulSnd k A X) = comulFst k A (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b =>
    rw [comulSnd_apply, LinearMap.lTensor_tmul, rotLeft_assoc_symm_tmul, comulFst_apply,
      TensorProduct.comm_tmul, LinearMap.rTensor_tmul]

/-- Rotating `X₁₂` gives the leg `13` of the flip of `X`. -/
theorem rotLeft_leg12 (X : A ⊗[k] A) :
    rotLeft k A (leg12 k X) = leg13 k (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- Rotating `X₁₃` gives the leg `23` of the flip of `X`. -/
theorem rotLeft_leg13 (X : A ⊗[k] A) :
    rotLeft k A (leg13 k X) = leg23 k (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- Rotating `(Δ ⊗ id)(X)` backwards gives `(id ⊗ Δ)` of the flip of `X`. -/
theorem rotRight_comulFst (X : A ⊗[k] A) :
    rotRight k A (comulFst k A X) = comulSnd k A (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b =>
    rw [comulFst_apply, LinearMap.rTensor_tmul, rotRight_tmul', comulSnd_apply,
      TensorProduct.comm_tmul, LinearMap.lTensor_tmul]

/-- Rotating `X₂₃` backwards gives the leg `13` of the flip of `X`. -/
theorem rotRight_leg23 (X : A ⊗[k] A) :
    rotRight k A (leg23 k X) = leg13 k (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- Rotating `X₁₃` backwards gives the leg `12` of the flip of `X`. -/
theorem rotRight_leg13 (X : A ⊗[k] A) :
    rotRight k A (leg13 k X) = leg12 k (TensorProduct.comm k A A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

/-- The flip of two-tensors is multiplicative. -/
theorem comm_mul (X Y : A ⊗[k] A) :
    TensorProduct.comm k A A (X * Y) =
      TensorProduct.comm k A A X * TensorProduct.comm k A A Y :=
  map_mul (Algebra.TensorProduct.comm k A A) X Y

/-- The flip of two-tensors preserves `1`. -/
theorem comm_one : TensorProduct.comm k A A (1 : A ⊗[k] A) = 1 :=
  map_one (Algebra.TensorProduct.comm k A A)

/-- If `R` is a universal R-matrix with inverse `R'`, then the flip of `R'` is a universal
R-matrix. -/
theorem IsUniversalRMatrix.comm_inv {R R' : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (h1 : R * R' = 1) (h2 : R' * R = 1) :
    IsUniversalRMatrix k (TensorProduct.comm k A A R') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨TensorProduct.comm k A A R', TensorProduct.comm k A A R,
      by rw [← comm_mul, h2, comm_one], by rw [← comm_mul, h1, comm_one]⟩, rfl⟩
  · intro x
    have h := hR.mul_comul x
    have h3 : Coalgebra.comul (R := k) x * R' =
        R' * TensorProduct.comm k A A (Coalgebra.comul (R := k) x) := by
      calc Coalgebra.comul (R := k) x * R'
          = R' * (R * Coalgebra.comul (R := k) x) * R' := by
            rw [← mul_assoc, h2, one_mul]
        _ = R' * TensorProduct.comm k A A (Coalgebra.comul (R := k) x) := by
            rw [h, mul_assoc, mul_assoc, h1, mul_one]
    have h4 := congrArg (TensorProduct.comm k A A) h3
    rw [comm_mul, comm_mul] at h4
    simpa using h4.symm
  · have h := congrArg (rotLeft k A) (hR.comulSnd_inv h1 h2)
    rw [rotLeft_comulSnd, map_mul, rotLeft_leg12, rotLeft_leg13, comulFst_apply] at h
    exact h
  · have h := congrArg (rotRight k A) (hR.comulFst_inv h1 h2)
    rw [rotRight_comulFst, map_mul, rotRight_leg23, rotRight_leg13, comulSnd_apply] at h
    exact h

/-- For a universal R-matrix `R`, the flip of `R⁻¹ = (S ⊗ id)(R)` is a universal R-matrix:
`(R₂₁)⁻¹` is again a quasitriangular structure. -/
theorem IsUniversalRMatrix.comm_antipode_rTensor {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsUniversalRMatrix k (TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R)) :=
  hR.comm_inv hR.mul_antipode_rTensor hR.antipode_rTensor_mul

/-! ### Cocommutativity -/

/-- A Hopf algebra whose multiplication is commutative and that has a universal R-matrix is
cocommutative. -/
theorem IsUniversalRMatrix.comm_comul_of_mul_comm {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (hc : ∀ a b : A, a * b = b * a) (x : A) :
    TensorProduct.comm k A A (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x := by
  have hc2 : ∀ X Y : A ⊗[k] A, X * Y = Y * X := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hc a c,
          hc b d]
      | add y z hy hz => rw [mul_add, add_mul, hy, hz]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  have h := hR.mul_comul x
  rw [hc2] at h
  exact (hR.isUnit.mul_left_injective h).symm

/-- A commutative Hopf algebra that has a universal R-matrix is cocommutative. -/
theorem IsUniversalRMatrix.comm_comul_of_commutative {B : Type*} [CommRing B] [HopfAlgebra k B]
    {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) (x : B) :
    TensorProduct.comm k B B (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x :=
  hR.comm_comul_of_mul_comm mul_comm x

/-- `1 ⊗ 1` is a universal R-matrix exactly when the coproduct is cocommutative. -/
theorem isUniversalRMatrix_one_iff :
    IsUniversalRMatrix k (1 : A ⊗[k] A) ↔
      ∀ x : A, TensorProduct.comm k A A (Coalgebra.comul (R := k) x) =
        Coalgebra.comul (R := k) x := by
  constructor
  · intro h x
    simpa using (h.mul_comul x).symm
  · intro h
    refine ⟨isUnit_one, fun x => by simp [h x], ?_, ?_⟩
    · simp [Algebra.TensorProduct.one_def]
    · simp [Algebra.TensorProduct.one_def]

/-! ### The hexagon identities through algebra maps -/

section MapComp

variable {K B C D E : Type*} [CommRing K] [Ring B] [Algebra K B] [Ring C] [Algebra K C]
  [Ring D] [Algebra K D] [Ring E] [Algebra K E]

/-- `(f ∘ g) ⊗ id = (f ⊗ id) ∘ (g ⊗ id)` on elements. -/
theorem map_comp_id_apply (f : C →ₐ[K] D) (g : B →ₐ[K] C) (x : B ⊗[K] E) :
    Algebra.TensorProduct.map (f.comp g) (AlgHom.id K E) x =
      Algebra.TensorProduct.map f (AlgHom.id K E)
        (Algebra.TensorProduct.map g (AlgHom.id K E) x) := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

/-- `id ⊗ (f ∘ g) = (id ⊗ f) ∘ (id ⊗ g)` on elements. -/
theorem map_id_comp_apply (f : C →ₐ[K] D) (g : B →ₐ[K] C) (x : E ⊗[K] B) :
    Algebra.TensorProduct.map (AlgHom.id K E) (f.comp g) x =
      Algebra.TensorProduct.map (AlgHom.id K E) f
        (Algebra.TensorProduct.map (AlgHom.id K E) g x) := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

end MapComp

/-- The associator sends `R₁₃` to `(id ⊗ (b ↦ 1 ⊗ b))(R)`. -/
theorem assoc_leg13 (X : A ⊗[k] A) :
    Algebra.TensorProduct.assoc k k k A A A (leg13 k X) =
      Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeRight X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- The associator sends `R₁₂` to `(id ⊗ (b ↦ b ⊗ 1))(R)`. -/
theorem assoc_leg12 (X : A ⊗[k] A) :
    Algebra.TensorProduct.assoc k k k A A A (leg12 k X) =
      Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeLeft X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rfl

/-- The first hexagon identity `(Δ ⊗ id)(R) = R₁₃ R₂₃` with every map an algebra map: `R₁₃`
and `R₂₃` are the images of `R` under `a ⊗ b ↦ (a ⊗ 1) ⊗ b` and `a ⊗ b ↦ (1 ⊗ a) ⊗ b`. -/
theorem IsUniversalRMatrix.map_comulAlgHom_id {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) R =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A) R := by
  have h := hR.comul_fst
  rw [← comulFst_apply] at h
  exact h

/-- The second hexagon identity `(id ⊗ Δ)(R) = R₁₃ R₁₂` in `A ⊗ (A ⊗ A)`, with every map an
algebra map: `R₁₃` and `R₁₂` are the images of `R` under `a ⊗ b ↦ a ⊗ (1 ⊗ b)` and
`a ⊗ b ↦ a ⊗ (b ⊗ 1)`. -/
theorem IsUniversalRMatrix.map_id_comulAlgHom {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) R =
      Algebra.TensorProduct.map (AlgHom.id k A)
          (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) R *
        Algebra.TensorProduct.map (AlgHom.id k A)
          (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) R := by
  have h := hR.comul_snd
  rw [← comulSnd_apply] at h
  have h' := congrArg (Algebra.TensorProduct.assoc k k k A A A) h
  rw [map_mul, assoc_leg13, assoc_leg12] at h'
  rw [← h']
  simp [comulSnd]

/-- The first hexagon identity pushed along an algebra map `ι` out of `A ⊗ A`:
`((ι ∘ Δ) ⊗ id)(R) = ((a ↦ ι (a ⊗ 1)) ⊗ id)(R) * ((a ↦ ι (1 ⊗ a)) ⊗ id)(R)`. -/
theorem IsUniversalRMatrix.map_comp_comulAlgHom_id {C : Type*} [Ring C] [Algebra k C]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (ι : A ⊗[k] A →ₐ[k] C) :
    Algebra.TensorProduct.map (ι.comp (Bialgebra.comulAlgHom k A)) (AlgHom.id k A) R =
      Algebra.TensorProduct.map (ι.comp Algebra.TensorProduct.includeLeft) (AlgHom.id k A) R *
        Algebra.TensorProduct.map (ι.comp Algebra.TensorProduct.includeRight)
          (AlgHom.id k A) R := by
  rw [map_comp_id_apply, map_comp_id_apply, map_comp_id_apply, hR.map_comulAlgHom_id, map_mul]

/-- The second hexagon identity pushed along an algebra map `ι` out of `A ⊗ A`:
`(id ⊗ (ι ∘ Δ))(R) = (id ⊗ (b ↦ ι (1 ⊗ b)))(R) * (id ⊗ (b ↦ ι (b ⊗ 1)))(R)`. -/
theorem IsUniversalRMatrix.map_id_comp_comulAlgHom {C : Type*} [Ring C] [Algebra k C]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (ι : A ⊗[k] A →ₐ[k] C) :
    Algebra.TensorProduct.map (AlgHom.id k A) (ι.comp (Bialgebra.comulAlgHom k A)) R =
      Algebra.TensorProduct.map (AlgHom.id k A) (ι.comp Algebra.TensorProduct.includeRight) R *
        Algebra.TensorProduct.map (AlgHom.id k A) (ι.comp Algebra.TensorProduct.includeLeft)
          R := by
  rw [map_id_comp_apply, map_id_comp_apply, map_id_comp_apply, hR.map_id_comulAlgHom, map_mul]

end Hopf
