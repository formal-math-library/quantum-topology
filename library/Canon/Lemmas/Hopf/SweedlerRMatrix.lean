/-
The triangular structures of Sweedler's four-dimensional Hopf algebra, in Mathlib's vocabulary.
-/
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.TensorForm
import Mathlib.Tactic.Module

/-!
# The R-matrices of Sweedler's Hopf algebra

For a parameter `a` of the ground ring `R`, the two-tensor

`T_a = (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) + a (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)`

of Sweedler's Hopf algebra satisfies, up to powers of `2`, the identities of a triangular
structure. When `h` is an inverse of `2` in `R`, the tensor `R_a = h T_a` satisfies them exactly.
Every identity is stated with Mathlib's maps alone, so that tests and counter-proofs can use it.

The two hexagon identities distinguish the order of the factors: for `a ≠ 0` neither
`(Δ ⊗ id)(R_a) = (R_a)₂₃ (R_a)₁₃` nor `(id ⊗ Δ)(R_a) = (R_a)₁₂ (R_a)₁₃` holds, as the
coordinates along `1 ⊗ x ⊗ x` and `x ⊗ 1 ⊗ x` show.
-/

open TensorProduct

namespace Hopf

namespace Sweedler

variable {R : Type*} [CommRing R]

/-- The two-tensor `(1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) + a (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)`. -/
def rTensor (a : R) : Sweedler R ⊗[R] Sweedler R :=
  ((1 : Sweedler R) ⊗ₜ[R] (1 : Sweedler R) + (1 : Sweedler R) ⊗ₜ[R] g + g ⊗ₜ[R] (1 : Sweedler R)
      - g ⊗ₜ[R] g)
    + a • (x ⊗ₜ[R] x + x ⊗ₜ[R] gx - gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx)

/-- The two-tensor `h T_a`; it is the R-matrix `R_a` when `h` is an inverse of `2`. -/
def rMatrix (h a : R) : Sweedler R ⊗[R] Sweedler R :=
  h • rTensor a

/-- The flip of `T_a`. -/
theorem comm_rTensor (a : R) :
    TensorProduct.comm R (Sweedler R) (Sweedler R) (rTensor a) =
      ((1 : Sweedler R) ⊗ₜ[R] (1 : Sweedler R) + g ⊗ₜ[R] (1 : Sweedler R)
          + (1 : Sweedler R) ⊗ₜ[R] g - g ⊗ₜ[R] g)
        + a • (x ⊗ₜ[R] x + gx ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] gx) := by
  simp [rTensor]

/-- The numeral `4` of the tensor square is `4 • (1 ⊗ 1)`. -/
theorem four_eq_smul_one_tmul_one :
    (4 : Sweedler R ⊗[R] Sweedler R) =
      (4 : R) • ((1 : Sweedler R) ⊗ₜ[R] (1 : Sweedler R)) := by
  rw [← Algebra.TensorProduct.one_def, ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  norm_num

/-- `T_a T_a^{21} = 4`. -/
theorem rTensor_mul_comm (a : R) :
    rTensor a * TensorProduct.comm R (Sweedler R) (Sweedler R) (rTensor a) = 4 := by
  rw [comm_rTensor, four_eq_smul_one_tmul_one]
  simp only [rTensor, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, g_mul_gx,
    gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, tmul_zero, neg_tmul, tmul_neg,
    neg_neg]
  module

/-- `T_a^{21} T_a = 4`. -/
theorem comm_mul_rTensor (a : R) :
    TensorProduct.comm R (Sweedler R) (Sweedler R) (rTensor a) * rTensor a = 4 := by
  rw [comm_rTensor, four_eq_smul_one_tmul_one]
  simp only [rTensor, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, g_mul_gx,
    gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, tmul_zero, neg_tmul, tmul_neg,
    neg_neg]
  module

/-- `T_a Δ(y) = Δᵒᵖ(y) T_a`, as an identity of linear maps in `y`. -/
theorem mulLeft_rTensor_comp_comul (a : R) :
    LinearMap.mulLeft R (rTensor a) ∘ₗ Coalgebra.comul =
      LinearMap.mulRight R (rTensor a) ∘ₗ
        (TensorProduct.comm R (Sweedler R) (Sweedler R)).toLinearMap ∘ₗ Coalgebra.comul := by
  ext <;>
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearEquiv.coe_coe, Bialgebra.comul_one, comul_g, comul_x, comul_gx, map_add,
      TensorProduct.comm_tmul, Algebra.TensorProduct.one_def,
      rTensor, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, g_mul_gx,
      gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, tmul_zero, zero_tmul, neg_tmul, tmul_neg,
      neg_neg]
    try module

/-- `T_a Δ(y) = Δᵒᵖ(y) T_a` for every `y`. -/
theorem rTensor_mul_comul (a : R) (y : Sweedler R) :
    rTensor a * Coalgebra.comul (R := R) y =
      TensorProduct.comm R (Sweedler R) (Sweedler R) (Coalgebra.comul (R := R) y) * rTensor a :=
  LinearMap.congr_fun (mulLeft_rTensor_comp_comul a) y

/-- First hexagon identity up to the scalar `2`: `2 (Δ ⊗ id)(T_a) = (T_a)₁₃ (T_a)₂₃`. -/
theorem rTensor_comul_rTensor (a : R) :
    (2 : R) • (Coalgebra.comul (R := R) (A := Sweedler R)).rTensor (Sweedler R) (rTensor a) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rTensor a) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rTensor a) := by
  simp only [rTensor, map_add, map_sub, map_smul, LinearMap.rTensor_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
    Bialgebra.comul_one, comul_g, comul_x, comul_gx, Algebra.TensorProduct.one_def,
    mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, g_mul_gx,
    gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, tmul_zero, tmul_neg,
    add_tmul]
  module

/-- Second hexagon identity up to the scalar `2`: `2 (id ⊗ Δ)(T_a) = (T_a)₁₃ (T_a)₁₂`. -/
theorem lTensor_comul_rTensor (a : R) :
    (2 : R) • (TensorProduct.assoc R (Sweedler R) (Sweedler R) (Sweedler R)).symm
        ((Coalgebra.comul (R := R) (A := Sweedler R)).lTensor (Sweedler R) (rTensor a)) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rTensor a) *
        (Algebra.TensorProduct.includeLeft :
          Sweedler R ⊗[R] Sweedler R →ₐ[R] (Sweedler R ⊗[R] Sweedler R) ⊗[R] Sweedler R)
          (rTensor a) := by
  simp only [rTensor, map_add, map_sub, map_smul, LinearMap.lTensor_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
    AlgHom.coe_id, id_eq, tmul_add, TensorProduct.assoc_symm_tmul,
    Bialgebra.comul_one, comul_g, comul_x, comul_gx, Algebra.TensorProduct.one_def,
    mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, g_mul_gx,
    gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, zero_tmul, neg_tmul]
  module

/-- The map `α ⊗ β ↦ S(β) α` sends `T_a` to `2 g`. -/
theorem mul'_comm_lTensor_antipode_rTensor (a : R) :
    LinearMap.mul' R (Sweedler R) (TensorProduct.comm R (Sweedler R) (Sweedler R)
        ((HopfAlgebra.antipode R).lTensor (Sweedler R) (rTensor a))) = (2 : R) • g := by
  simp only [rTensor, map_add, map_sub, map_smul, LinearMap.lTensor_tmul,
    TensorProduct.comm_tmul, LinearMap.mul'_apply, HopfAlgebra.antipode_one, antipode_g,
    antipode_x, antipode_gx, one_mul, mul_one, g_mul_g,
    x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, neg_mul, neg_zero]
  module

/-! ### The normalised tensor `R_a = h T_a` with `2 h = 1` -/

section Normalised

variable {h : R}

/-- `R_a (R_a)₂₁ = 1` when `2 h = 1`. -/
theorem rMatrix_mul_comm (hh : 2 * h = 1) (a : R) :
    rMatrix h a * TensorProduct.comm R (Sweedler R) (Sweedler R) (rMatrix h a) = 1 := by
  have h4 : h * h * 4 = 1 := by linear_combination (2 * h + 1) * hh
  rw [rMatrix, map_smul, smul_mul_smul_comm, rTensor_mul_comm, four_eq_smul_one_tmul_one,
    smul_smul, h4, one_smul, Algebra.TensorProduct.one_def]

/-- `(R_a)₂₁ R_a = 1` when `2 h = 1`. -/
theorem comm_mul_rMatrix (hh : 2 * h = 1) (a : R) :
    TensorProduct.comm R (Sweedler R) (Sweedler R) (rMatrix h a) * rMatrix h a = 1 := by
  have h4 : h * h * 4 = 1 := by linear_combination (2 * h + 1) * hh
  rw [rMatrix, map_smul, smul_mul_smul_comm, comm_mul_rTensor, four_eq_smul_one_tmul_one,
    smul_smul, h4, one_smul, Algebra.TensorProduct.one_def]

/-- `R_a Δ(y) = Δᵒᵖ(y) R_a` for every `y`. -/
theorem rMatrix_mul_comul (h a : R) (y : Sweedler R) :
    rMatrix h a * Coalgebra.comul (R := R) y =
      TensorProduct.comm R (Sweedler R) (Sweedler R) (Coalgebra.comul (R := R) y) * rMatrix h a := by
  rw [rMatrix, smul_mul_assoc, mul_smul_comm, rTensor_mul_comul]

/-- First hexagon identity: `(Δ ⊗ id)(R_a) = (R_a)₁₃ (R_a)₂₃` when `2 h = 1`. -/
theorem rTensor_comul_rMatrix (hh : 2 * h = 1) (a : R) :
    (Coalgebra.comul (R := R) (A := Sweedler R)).rTensor (Sweedler R) (rMatrix h a) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rMatrix h a) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rMatrix h a) := by
  have h2 : h = h * h * 2 := by linear_combination (-h) * hh
  rw [rMatrix, map_smul, map_smul, map_smul, smul_mul_smul_comm, ← rTensor_comul_rTensor,
    smul_smul, ← h2]

/-- Second hexagon identity: `(id ⊗ Δ)(R_a) = (R_a)₁₃ (R_a)₁₂` when `2 h = 1`. -/
theorem lTensor_comul_rMatrix (hh : 2 * h = 1) (a : R) :
    (TensorProduct.assoc R (Sweedler R) (Sweedler R) (Sweedler R)).symm
        ((Coalgebra.comul (R := R) (A := Sweedler R)).lTensor (Sweedler R) (rMatrix h a)) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rMatrix h a) *
        (Algebra.TensorProduct.includeLeft :
          Sweedler R ⊗[R] Sweedler R →ₐ[R] (Sweedler R ⊗[R] Sweedler R) ⊗[R] Sweedler R)
          (rMatrix h a) := by
  have h2 : h = h * h * 2 := by linear_combination (-h) * hh
  rw [rMatrix, map_smul, map_smul, map_smul, map_smul, smul_mul_smul_comm,
    ← lTensor_comul_rTensor, smul_smul, ← h2]

/-- The map `α ⊗ β ↦ S(β) α` sends `R_a` to `g` when `2 h = 1`. -/
theorem mul'_comm_lTensor_antipode_rMatrix (hh : 2 * h = 1) (a : R) :
    LinearMap.mul' R (Sweedler R) (TensorProduct.comm R (Sweedler R) (Sweedler R)
        ((HopfAlgebra.antipode R).lTensor (Sweedler R) (rMatrix h a))) = g := by
  have h2 : h * 2 = 1 := by linear_combination hh
  rw [rMatrix, map_smul, map_smul, map_smul, mul'_comm_lTensor_antipode_rTensor, smul_smul, h2,
    one_smul]

end Normalised

/-! ### The hexagon identities fail in the other order -/

/-- The coordinate of `(Δ ⊗ id)(T_a)` along `1 ⊗ x ⊗ x` is `a`. -/
theorem tensorForm₃_rTensor_comul_rTensor (a : R) :
    tensorForm₃ coeffOneLin coeffXLin coeffXLin
      ((Coalgebra.comul (R := R) (A := Sweedler R)).rTensor (Sweedler R) (rTensor a)) = a := by
  simp [rTensor, comul_g, comul_x, comul_gx, add_tmul]

/-- The coordinate of `(T_a)₂₃ (T_a)₁₃` along `1 ⊗ x ⊗ x` vanishes. -/
theorem tensorForm₃_leg23_mul_leg13_rTensor (a : R) :
    tensorForm₃ coeffOneLin coeffXLin coeffXLin
      (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rTensor a) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rTensor a)) = 0 := by
  simp only [rTensor, map_add, map_sub, map_smul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
    mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, g_mul_g, g_mul_x, x_mul_g, g_mul_gx,
    gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, tmul_zero, tmul_neg,
    map_neg, map_zero, smul_eq_mul, tensorForm₃_tmul, tensorForm_tmul, coeffOneLin_apply,
    coeffXLin_apply, one_coeffOne, one_coeffX, g_coeffOne, g_coeffX, x_coeffOne, x_coeffX,
    gx_coeffOne, gx_coeffX]
  ring

/-- The first hexagon identity in the other order, `(Δ ⊗ id)(R_a) = (R_a)₂₃ (R_a)₁₃`, forces
`a = 0` when `2 h = 1`. -/
theorem eq_zero_of_rTensor_comul_rMatrix {h a : R} (hh : 2 * h = 1)
    (H : (Coalgebra.comul (R := R) (A := Sweedler R)).rTensor (Sweedler R) (rMatrix h a) =
      Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rMatrix h a) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rMatrix h a)) : a = 0 := by
  have H' := congrArg (tensorForm₃ coeffOneLin coeffXLin coeffXLin) H
  rw [rMatrix, map_smul, map_smul, map_smul, map_smul, smul_mul_smul_comm, map_smul,
    tensorForm₃_rTensor_comul_rTensor, tensorForm₃_leg23_mul_leg13_rTensor, smul_eq_mul,
    smul_eq_mul, mul_zero] at H'
  linear_combination 2 * H' - a * hh

/-- The coordinate of `(id ⊗ Δ)(T_a)` along `x ⊗ 1 ⊗ x` is `a`. -/
theorem tensorForm₃_lTensor_comul_rTensor (a : R) :
    tensorForm₃ coeffXLin coeffOneLin coeffXLin
      ((TensorProduct.assoc R (Sweedler R) (Sweedler R) (Sweedler R)).symm
        ((Coalgebra.comul (R := R) (A := Sweedler R)).lTensor (Sweedler R) (rTensor a))) = a := by
  simp only [rTensor, map_add, map_sub, map_smul, LinearMap.lTensor_tmul, Bialgebra.comul_one,
    comul_g, comul_x, comul_gx, tmul_add, TensorProduct.assoc_symm_tmul, tensorForm₃_tmul,
    tensorForm_tmul, coeffOneLin_apply, coeffXLin_apply, one_coeffOne, one_coeffX, g_coeffOne,
    g_coeffX, x_coeffOne, x_coeffX, gx_coeffOne, gx_coeffX, Algebra.TensorProduct.one_def,
    smul_eq_mul]
  ring

/-- The coordinate of `(T_a)₁₂ (T_a)₁₃` along `x ⊗ 1 ⊗ x` vanishes. -/
theorem tensorForm₃_leg12_mul_leg13_rTensor (a : R) :
    tensorForm₃ coeffXLin coeffOneLin coeffXLin
      ((Algebra.TensorProduct.includeLeft :
          Sweedler R ⊗[R] Sweedler R →ₐ[R] (Sweedler R ⊗[R] Sweedler R) ⊗[R] Sweedler R)
          (rTensor a) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rTensor a)) = 0 := by
  simp only [rTensor, sub_eq_add_neg, ← neg_tmul, map_add, map_smul]
  simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
    AlgHom.coe_id, id_eq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, neg_mul, mul_neg, neg_neg, g_mul_g,
    g_mul_x, x_mul_g, g_mul_gx, gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, neg_zero,
    map_add, map_smul, smul_eq_mul, tensorForm₃_tmul, tensorForm_tmul, coeffOneLin_apply,
    coeffXLin_apply, one_coeffOne, one_coeffX, g_coeffOne, g_coeffX, x_coeffOne, x_coeffX,
    gx_coeffOne, gx_coeffX, neg_coeffX, zero_coeffX]
  ring

/-- The second hexagon identity in the other order, `(id ⊗ Δ)(R_a) = (R_a)₁₂ (R_a)₁₃`, forces
`a = 0` when `2 h = 1`. -/
theorem eq_zero_of_lTensor_comul_rMatrix {h a : R} (hh : 2 * h = 1)
    (H : (TensorProduct.assoc R (Sweedler R) (Sweedler R) (Sweedler R)).symm
        ((Coalgebra.comul (R := R) (A := Sweedler R)).lTensor (Sweedler R) (rMatrix h a)) =
      (Algebra.TensorProduct.includeLeft :
          Sweedler R ⊗[R] Sweedler R →ₐ[R] (Sweedler R ⊗[R] Sweedler R) ⊗[R] Sweedler R)
          (rMatrix h a) *
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : Sweedler R →ₐ[R] Sweedler R ⊗[R] Sweedler R)
          (AlgHom.id R (Sweedler R)) (rMatrix h a)) : a = 0 := by
  have H' := congrArg (tensorForm₃ coeffXLin coeffOneLin coeffXLin) H
  rw [rMatrix, map_smul, map_smul, map_smul, map_smul, map_smul, smul_mul_smul_comm, map_smul,
    tensorForm₃_lTensor_comul_rTensor, tensorForm₃_leg12_mul_leg13_rTensor, smul_eq_mul,
    smul_eq_mul, mul_zero] at H'
  linear_combination 2 * H' - a * hh

end Sweedler

end Hopf
