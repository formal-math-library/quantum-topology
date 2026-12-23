/-
The complex structure of a four-space which belongs to a two-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField

/-!
# The complex structure of a two-form

A two-form on an oriented Euclidean space of dimension four whose self-dual part is not zero gives a
complex structure, the product with the self-dual part of length one.

## Main definition

* `FurtherProofs.InstantonKnot.structureMatrix`: its matrix.

## Main results

* `FurtherProofs.InstantonKnot.structureMatrix_mul_self`: it is a complex structure.
* `FurtherProofs.InstantonKnot.structureMatrix_mul`: its matrix in a turned frame.
* `FurtherProofs.InstantonKnot.contDiffAt_structureMatrix`: it depends smoothly on the two-form.
-/

open scoped ContDiff Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (selfDual valueTurn)

/-- The product with the self-dual part of the two-form `a`, made of length one, up to the sign. -/
def structureMatrix (a : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -productMatrix (‖WithLp.toLp 2 (selfDual a)‖⁻¹ • fieldForm (WithLp.toLp 2 (selfDual a)))

theorem productMatrix_smul (c : ℝ) (w : Fin 4 → ℝ) :
    productMatrix (c • w) = c • productMatrix w := by
  ext i j
  simp [productMatrix, Finset.mul_sum, mul_assoc]

theorem productMatrix_fieldForm (u : PiLp 2 fun _ : Fin 3 => ℝ) : productMatrix (fieldForm u) =
    !![0, -u 0, -u 1, -u 2; u 0, 0, -u 2, u 1; u 1, u 2, 0, -u 0; u 2, -u 1, u 0, 0] := by
  have h1 : fieldForm u 1 = u 0 := rfl
  have h2 : fieldForm u 2 = u 1 := rfl
  have h3 : fieldForm u 3 = u 2 := rfl
  have h0 : fieldForm u 0 = 0 := rfl
  ext i j
  simp only [productMatrix, Fin.sum_univ_four, h0, h1, h2, h3]
  fin_cases i <;> fin_cases j <;> simp [symbolMatrix]

private theorem norm_sq (u : PiLp 2 fun _ : Fin 3 => ℝ) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp

variable {a : Matrix (Fin 4) (Fin 4) ℝ}

/-- **The matrix is a complex structure.** -/
theorem structureMatrix_mul_self (h : selfDual a ≠ 0) :
    structureMatrix a * structureMatrix a = -1 := by
  set p : PiLp 2 fun _ : Fin 3 => ℝ := WithLp.toLp 2 (selfDual a) with hp
  have h0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 fun h1 => h (congrArg WithLp.ofLp h1)
  have h1 : productMatrix (fieldForm p) * productMatrix (fieldForm p) =
      -(‖p‖ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [norm_sq, productMatrix_fieldForm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [structureMatrix, ← hp, productMatrix_smul, neg_mul_neg, smul_mul_smul_comm, h1, smul_neg,
    smul_smul]
  field_simp
  simp

theorem det_structureMatrix (h : selfDual a ≠ 0) : (structureMatrix a).det = 1 := by
  set p : PiLp 2 fun _ : Fin 3 => ℝ := WithLp.toLp 2 (selfDual a) with hp
  have h0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 fun h1 => h (congrArg WithLp.ofLp h1)
  have h1 : (productMatrix (fieldForm p)).det = (‖p‖ ^ 2) ^ 2 := by
    rw [norm_sq, productMatrix_fieldForm, Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove, Matrix.submatrix]
    ring
  rw [structureMatrix, ← hp, productMatrix_smul, ← smul_neg, Matrix.det_smul, Matrix.det_neg, h1]
  simp
  field_simp

/-- Positive multiples of a two-form have the same complex structure. -/
theorem structureMatrix_smul {c : ℝ} (hc : 0 < c) (a : Matrix (Fin 4) (Fin 4) ℝ) :
    structureMatrix (c • a) = structureMatrix a := by
  have h1 : WithLp.toLp 2 (selfDual (c • a)) = c • WithLp.toLp 2 (selfDual a) := by
    ext i
    simp [selfDual, mul_add]
  have h2 (u : PiLp 2 fun _ : Fin 3 => ℝ) : (fieldForm (c • u) : Fin 4 → ℝ) = c • fieldForm u := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [fieldForm]
  rw [structureMatrix, structureMatrix, h1, norm_smul, Real.norm_of_nonneg hc.le, h2, smul_smul,
    mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- The complex structure of a two-form whose self-dual part has length one. -/
theorem structureMatrix_of_norm_eq_one {u : PiLp 2 fun _ : Fin 3 => ℝ} (hu : ‖u‖ = 1)
    (h : ∀ i, selfDual a i = u i) : structureMatrix a = -productMatrix (fieldForm u) := by
  obtain rfl : WithLp.toLp 2 (selfDual a) = u := PiLp.ext h
  rw [structureMatrix, hu, inv_one, one_smul]

/-- **The complex structure depends smoothly** on the two-form. -/
theorem contDiffAt_structureMatrix (h : selfDual a ≠ 0) (i j : Fin 4) : ContDiffAt ℝ ∞
    (fun b : Fin 4 → Fin 4 → ℝ => structureMatrix (.of b) i j) fun i j => a i j := by
  have h1 (k l : Fin 4) : ContDiff ℝ ∞ fun b : Fin 4 → Fin 4 → ℝ => b k l := contDiff_apply_apply ..
  have h2 : ContDiff ℝ ∞ fun b : Fin 4 → Fin 4 → ℝ => WithLp.toLp 2 (selfDual b) :=
    (PiLp.contDiff_toLp (n := ∞)).comp (contDiff_pi.2 fun i => (h1 _ _).add (h1 _ _))
  have h3 : ContDiffAt ℝ ∞ (fun b : Fin 4 → Fin 4 → ℝ => ‖WithLp.toLp 2 (selfDual b)‖⁻¹)
      fun i j => a i j := by
    have h4 : WithLp.toLp 2 (selfDual a) ≠ 0 := fun h1 => h (congrArg WithLp.ofLp h1)
    exact (h2.contDiffAt.norm ℝ h4).inv (norm_ne_zero_iff.2 h4)
  have h4 (k : Fin 4) : ContDiff ℝ ∞ fun b : Fin 4 → Fin 4 → ℝ =>
      fieldForm (WithLp.toLp 2 (selfDual b)) k := by
    refine Fin.cases contDiff_const (fun k => ?_) k
    exact (h1 _ _).add (h1 _ _)
  simp only [structureMatrix, productMatrix, Matrix.neg_apply, Pi.smul_apply, smul_eq_mul]
  exact (ContDiffAt.sum fun k _ => (h3.mul (h4 k).contDiffAt).mul contDiffAt_const).neg

/-- The complex structure commutes with the symbol of the deformation operator. -/
theorem symbolMatrix_mul_structureMatrix (k : Fin 4) (a : Matrix (Fin 4) (Fin 4) ℝ) :
    symbolMatrix k * structureMatrix a = structureMatrix a * symbolMatrix k := by
  rw [structureMatrix, Matrix.mul_neg, Matrix.neg_mul, symbolMatrix_mul_productMatrix]

section Turn

variable {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (ha : aᵀ = -a)
include hR ha

/-- The self-dual part in a turned frame. -/
theorem fieldForm_turn : (fieldForm (WithLp.toLp 2 (selfDual (R * a * Rᵀ))) : Fin 4 → ℝ) =
    (valueTurn R).mulVec (fieldForm (WithLp.toLp 2 (selfDual a))) := by
  have h1 : R * a * Rᵀ = PropertyP.rotated R a := by
    funext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, PropertyP.rotated, Finset.sum_mul,
      smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 (i j : Fin 4) : a i j = -a j i := congrFun (congrFun ha j) i
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [fieldForm, valueTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · refine (congrArg (selfDual · i) h1).trans ((PropertyP.selfDual_rotated_eq hR h2 i).trans ?_)
    simp [fieldForm, valueTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem norm_turn :
    ‖WithLp.toLp 2 (selfDual (R * a * Rᵀ))‖ = ‖WithLp.toLp 2 (selfDual a)‖ := by
  have h1 (u : PiLp 2 fun _ : Fin 3 => ℝ) : ‖u‖ ^ 2 = fieldForm u ⬝ᵥ fieldForm u := by
    rw [norm_sq]
    simp [fieldForm, dotProduct, Fin.sum_univ_succ]
    ring
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h1, h1, fieldForm_turn hR ha, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    mul_eq_one_comm.1 (valueTurn_mul_transpose hR), Matrix.vecMul_one]

theorem selfDual_turn_ne_zero (h : selfDual a ≠ 0) : selfDual (R * a * Rᵀ) ≠ 0 := fun h' => h <| by
  have h1 := norm_turn hR ha
  rw [h', WithLp.toLp_zero, norm_zero, eq_comm, norm_eq_zero] at h1
  exact congrArg WithLp.ofLp h1

/-- **The complex structure in a turned frame.** -/
theorem structureMatrix_mul : structureMatrix (R * a * Rᵀ) * R = R * structureMatrix a := by
  rw [structureMatrix, structureMatrix, norm_turn hR ha, productMatrix_smul, productMatrix_smul,
    fieldForm_turn hR ha, Matrix.neg_mul, Matrix.smul_mul, ← mul_productMatrix hR, Matrix.mul_neg,
    Matrix.mul_smul]

/-- The complex structure on the values of the deformation operator in a turned frame. -/
theorem structureMatrix_mul_valueTurn :
    structureMatrix (R * a * Rᵀ) * valueTurn R = valueTurn R * structureMatrix a := by
  rw [structureMatrix, structureMatrix, norm_turn hR ha, productMatrix_smul, productMatrix_smul,
    fieldForm_turn hR ha, Matrix.neg_mul, Matrix.smul_mul, ← valueTurn_mul_productMatrix hR,
    Matrix.mul_neg, Matrix.mul_smul]

end Turn

end FurtherProofs.InstantonKnot
