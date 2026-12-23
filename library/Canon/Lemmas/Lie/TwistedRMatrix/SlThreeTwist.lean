/-
An outer automorphism of order six of the traceless matrices of size three.
-/
import Canon.Lie.RootLength
import Mathlib.Algebra.Lie.Classical
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# An outer automorphism of order six

Let `ω` be the primitive sixth root of unity `exp (2 π i / 6)` and `P` the matrix with the entries
`1`, `ω²`, `ω⁴` on the antidiagonal.  The automorphism `x ↦ -P xᵀ P⁻¹` of the traceless complex
matrices of size three fixes the multiples of `D = diag (1, 0, -1)`.  Its eigenvectors for `ω` are
spanned by `E₀₁ + E₁₂` and `E₂₀`, which have the eigenvalues `1` and `-2` under `D` and generate the
Lie algebra.
-/

noncomputable section

open Module Matrix
open LieAlgebra.SpecialLinear (sl)

namespace FurtherNotions.OuterExample

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The iterates of an automorphism on an eigenvector. -/
theorem iterate_apply_of_eq_smul {g : Type*} [LieRing g] [LieAlgebra ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {z : ℂ}
    {y : g} (hy : C y = z • y) (k : ℕ) : C^[k] y = z ^ k • y := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, hy, smul_smul, pow_succ]

/-- An automorphism with generating eigenvectors for an `n`-th root of unity has an order that
divides `n`. -/
theorem iterate_apply_of_lieSpan_eq_top {g : Type*} [LieRing g] [LieAlgebra ℂ g] (C : g ≃ₗ⁅ℂ⁆ g)
    {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (h : LieSubalgebra.lieSpan ℂ g {x | C x = z • x} = ⊤) (x : g) :
    C^[n] x = x := by
  have hx : x ∈ LieSubalgebra.lieSpan ℂ g {x | C x = z • x} := h ▸ LieSubalgebra.mem_top x
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => rw [iterate_apply_of_eq_smul hy, hz, one_smul]
  | zero => exact iterate_map_zero C n
  | add x y _ _ hx hy => rw [iterate_map_add, hx, hy]
  | smul a x _ hx =>
    have h : Function.Commute C (a • ·) := fun x => map_smul C a x
    exact (h.iterate_left n x).trans (congrArg (a • ·) hx)
  | lie x y _ _ hx hy =>
    have : ∀ k : ℕ, C^[k] ⁅x, y⁆ = ⁅C^[k] x, C^[k] y⁆ := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, LieEquiv.map_lie]
    rw [this, hx, hy]

/-- The primitive sixth root of unity. -/
def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))

/-- Its cube is `-1`. -/
theorem ω_cube : ω ^ 3 = -1 := by
  rw [ω, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- It is a sixth root of unity. -/
theorem ω_pow_six : ω ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl, pow_mul, ω_cube, neg_one_sq]

/-- It is a root of `X² - X + 1`. -/
theorem ω_sq : ω ^ 2 = ω - 1 := by
  have h : ω ^ 2 ≠ 1 :=
    (Complex.isPrimitiveRoot_exp 6 (by norm_num)).pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h1 : ω + 1 ≠ 0 := fun h1 => h (by linear_combination (ω - 1) * h1)
  exact mul_left_cancel₀ h1 (by linear_combination ω_cube)

/-- It is invertible. -/
theorem ω_ne_zero : ω ≠ 0 := Complex.exp_ne_zero _

/-- The matrix of the example. -/
def P : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, ω ^ 2, 0; ω ^ 4, 0, 0]

/-- Its inverse. -/
def Q : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, ω ^ 2; 0, ω ^ 4, 0; 1, 0, 0]

/-- The two matrices are inverse to each other. -/
theorem P_mul_Q : P * Q = 1 := by
  have h := ω_pow_six
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three, ← pow_add, h]

/-- The two matrices are inverse to each other. -/
theorem Q_mul_P : Q * P = 1 := mul_eq_one_comm.1 P_mul_Q

/-- The automorphism `x ↦ -P xᵀ P⁻¹` of the traceless matrices of size three. -/
def twist : sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ where
  toFun x := ⟨-(P * x.1ᵀ * Q), by
    have hx : Matrix.trace x.1 = 0 := x.2
    change Matrix.trace (_ : Matrix (Fin 3) (Fin 3) ℂ) = 0
    rw [trace_neg, trace_mul_comm, ← mul_assoc, Q_mul_P, one_mul, trace_transpose, hx, neg_zero]⟩
  invFun y := ⟨-(Q * y.1 * P)ᵀ, by
    have hy : Matrix.trace y.1 = 0 := y.2
    change Matrix.trace (_ : Matrix (Fin 3) (Fin 3) ℂ) = 0
    rw [trace_neg, trace_transpose, trace_mul_comm, ← mul_assoc, P_mul_Q, one_mul, hy, neg_zero]⟩
  map_add' x y := Subtype.ext <| by
    change -(P * (x.1 + y.1)ᵀ * Q) = -(P * x.1ᵀ * Q) + -(P * y.1ᵀ * Q)
    rw [transpose_add, mul_add, add_mul, neg_add]
  map_smul' c x := Subtype.ext <| by
    change -(P * (c • x.1)ᵀ * Q) = c • -(P * x.1ᵀ * Q)
    rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  map_lie' {x y} := Subtype.ext <| by
    change -(P * (x.1 * y.1 - y.1 * x.1)ᵀ * Q) =
      -(P * x.1ᵀ * Q) * -(P * y.1ᵀ * Q) - -(P * y.1ᵀ * Q) * -(P * x.1ᵀ * Q)
    have h : ∀ a b : Matrix (Fin 3) (Fin 3) ℂ, P * a * Q * (P * b * Q) = P * (a * b) * Q :=
      fun a b => by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (P * a), Q_mul_P, mul_one, mul_assoc P]
    rw [neg_mul_neg, neg_mul_neg, h, h, transpose_sub, transpose_mul, transpose_mul, mul_sub,
      sub_mul, neg_sub]
  left_inv x := Subtype.ext <| by
    change -(Q * -(P * x.1ᵀ * Q) * P)ᵀ = x.1
    rw [mul_neg, neg_mul, transpose_neg, neg_neg, mul_assoc P, ← mul_assoc Q, Q_mul_P, one_mul,
      mul_assoc, Q_mul_P, mul_one, transpose_transpose]
  right_inv y := Subtype.ext <| by
    change -(P * (-(Q * y.1 * P)ᵀ)ᵀ * Q) = y.1
    rw [transpose_neg, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc Q, ← mul_assoc P,
      P_mul_Q, one_mul, mul_assoc, P_mul_Q, mul_one]

/-- The entries of the image. -/
theorem twist_apply (x : sl (Fin 3) ℂ) : (twist x).1 =
    !![-x.1 2 2, ω * x.1 1 2, -ω ^ 2 * x.1 0 2; -ω ^ 2 * x.1 2 1, -x.1 1 1, ω * x.1 0 1;
      ω * x.1 2 0, -ω ^ 2 * x.1 1 0, -x.1 0 0] := by
  have h3 := ω_cube
  have h4 : ω ^ 4 = -ω := by rw [pow_succ, h3, neg_one_mul]
  change -(P * x.1ᵀ * Q) = _
  ext i j
  rw [Matrix.neg_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [P, Q, h4]
  exacts [by ring, by ring, by linear_combination x.1 1 1 * h3, by linear_combination -x.1 0 1 * h4,
    by ring, by linear_combination x.1 0 0 * h3]

/-- The matrix units off the diagonal. -/
def E (i j : Fin 3) (h : i ≠ j := by decide) : sl (Fin 3) ℂ :=
  LieAlgebra.SpecialLinear.single i j h 1

/-- The entries of a matrix unit. -/
theorem val_E {i j : Fin 3} (h : i ≠ j) : (E i j h).1 = Matrix.single i j 1 := rfl

/-- A traceless matrix in terms of the units and their brackets. -/
theorem eq_sum (x : sl (Fin 3) ℂ) :
    x = x.1 0 1 • E 0 1 + x.1 0 2 • E 0 2 + x.1 1 0 • E 1 0 + x.1 1 2 • E 1 2 + x.1 2 0 • E 2 0 +
      x.1 2 1 • E 2 1 + x.1 0 0 • ⁅E 0 2, E 2 0⁆ + x.1 1 1 • ⁅E 1 2, E 2 1⁆ := by
  have hx : Matrix.trace x.1 = 0 := x.2
  rw [Matrix.trace_fin_three] at hx
  refine Subtype.ext ?_
  change x.1 = x.1 0 1 • (E 0 1).1 + x.1 0 2 • (E 0 2).1 + x.1 1 0 • (E 1 0).1 +
    x.1 1 2 • (E 1 2).1 + x.1 2 0 • (E 2 0).1 + x.1 2 1 • (E 2 1).1 +
    x.1 0 0 • ((E 0 2).1 * (E 2 0).1 - (E 2 0).1 * (E 0 2).1) +
    x.1 1 1 • ((E 1 2).1 * (E 2 1).1 - (E 2 1).1 * (E 1 2).1)
  simp only [val_E, Matrix.single_mul_single_same, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination hx

/-- The diagonal matrix with the entries `1`, `0` and `-1`. -/
def D : sl (Fin 3) ℂ := ⁅E 0 2, E 2 0⁆

/-- The entries of `D`. -/
theorem val_D : D.1 = Matrix.diagonal ![1, 0, -1] := by
  change (E 0 2).1 * (E 2 0).1 - (E 2 0).1 * (E 0 2).1 = _
  rw [val_E, val_E, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The fixed vectors are the multiples of `D`. -/
theorem twist_eq_self_iff {x : sl (Fin 3) ℂ} : twist x = x ↔ x ∈ Submodule.span ℂ {D} := by
  constructor
  · intro h
    have h2 := ω_sq
    have h' : ∀ i j, (twist x).1 i j = x.1 i j := fun i j => by rw [h]
    rw [twist_apply] at h'
    have h00 : -x.1 2 2 = x.1 0 0 := h' 0 0
    have h01 : ω * x.1 1 2 = x.1 0 1 := h' 0 1
    have h02 : -ω ^ 2 * x.1 0 2 = x.1 0 2 := h' 0 2
    have h10 : -ω ^ 2 * x.1 2 1 = x.1 1 0 := h' 1 0
    have h11 : -x.1 1 1 = x.1 1 1 := h' 1 1
    have h12 : ω * x.1 0 1 = x.1 1 2 := h' 1 2
    have h20 : ω * x.1 2 0 = x.1 2 0 := h' 2 0
    have h21 : -ω ^ 2 * x.1 1 0 = x.1 2 1 := h' 2 1
    have e01 : x.1 0 1 = 0 := by
      linear_combination (-(1 + ω) / 3) * (ω * h12 + h01) + x.1 0 1 * (2 + ω) / 3 * h2
    have e12 : x.1 1 2 = 0 := by rw [← h12, e01, mul_zero]
    have e02 : x.1 0 2 = 0 := by linear_combination (ω - 1) * h02 + ω * x.1 0 2 * h2
    have e10 : x.1 1 0 = 0 := by
      linear_combination (ω - 2) / 3 * (-ω ^ 2 * h21 + h10) -
        (ω ^ 3 - ω ^ 2 - 2 * ω - 1) / 3 * x.1 1 0 * h2
    have e21 : x.1 2 1 = 0 := by rw [← h21, e10, mul_zero]
    have e20 : x.1 2 0 = 0 := by linear_combination -ω * h20 + x.1 2 0 * h2
    have e11 : x.1 1 1 = 0 := neg_eq_self.1 h11
    refine Submodule.mem_span_singleton.2 ⟨x.1 0 0, Subtype.ext ?_⟩
    change x.1 0 0 • D.1 = x.1
    rw [val_D]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01, e02, e10, e11, e12, e20, e21, ← h00]
  · intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [map_smul]
    congr 1
    refine Subtype.ext ?_
    rw [twist_apply, val_D]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The fixed subalgebra. -/
def line : LieSubalgebra ℂ (sl (Fin 3) ℂ) where
  toSubmodule := Submodule.span ℂ {D}
  lie_mem' {x y} hx hy := twist_eq_self_iff.1 <| by
    rw [LieEquiv.map_lie, twist_eq_self_iff.2 hx, twist_eq_self_iff.2 hy]

/-- The brackets of matrix units. -/
theorem lie_E {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅E i j hij, E j k hjk⁆ = E i k hik := Subtype.ext <| by
  change (E i j hij).1 * (E j k hjk).1 - (E j k hjk).1 * (E i j hij).1 = (E i k hik).1
  rw [val_E, val_E, val_E, Matrix.single_mul_single_same, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm, sub_zero]

/-- A first eigenvector for `ω`. -/
theorem twist_E_add : twist (E 0 1 + E 1 2) = ω • (E 0 1 + E 1 2) := Subtype.ext <| by
  rw [twist_apply]
  change _ = ω • ((E 0 1).1 + (E 1 2).1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_E]

/-- A second eigenvector for `ω`. -/
theorem twist_E_two_zero : twist (E 2 0) = ω • E 2 0 := Subtype.ext <| by
  rw [twist_apply]
  change _ = ω • (E 2 0).1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_E]

/-- A bracket that separates the two summands of the first eigenvector. -/
theorem lie_lie_lie : ⁅⁅E 0 1 + E 1 2, ⁅E 0 1 + E 1 2, E 2 0⁆⁆, E 0 1 + E 1 2⁆ =
    (3 : ℂ) • (E 0 1 - E 1 2) := Subtype.ext <| by
  have hm : ∀ x y : sl (Fin 3) ℂ, (⁅x, y⁆).1 = x.1 * y.1 - y.1 * x.1 := fun _ _ => rfl
  have hv : (E 0 1 + E 1 2).1 = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
    change (E 0 1).1 + (E 1 2).1 = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [val_E]
  have hw : (E 2 0).1 = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [val_E]
  rw [hm, hm, hm, hv, hw]
  change _ = (3 : ℂ) • ((E 0 1).1 - (E 1 2).1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_E] <;> norm_num

/-- The eigenvectors for `ω` generate the Lie algebra. -/
theorem lieSpan_eq_top : LieSubalgebra.lieSpan ℂ (sl (Fin 3) ℂ) {x | twist x = ω • x} = ⊤ := by
  set S := LieSubalgebra.lieSpan ℂ (sl (Fin 3) ℂ) {x | twist x = ω • x}
  have hv : E 0 1 + E 1 2 ∈ S := LieSubalgebra.subset_lieSpan twist_E_add
  have h20 : E 2 0 ∈ S := LieSubalgebra.subset_lieSpan twist_E_two_zero
  have hs : E 0 1 - E 1 2 ∈ S := by
    have h := S.smul_mem (3 : ℂ)⁻¹ (S.lie_mem (S.lie_mem hv (S.lie_mem hv h20)) hv)
    rwa [lie_lie_lie, inv_smul_smul₀ (by norm_num)] at h
  have h01 : E 0 1 ∈ S := by
    have h := S.smul_mem (2 : ℂ)⁻¹ (S.add_mem hv hs)
    rwa [add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)] at h
  have h12 : E 1 2 ∈ S := by simpa using S.sub_mem hv h01
  have h02 : E 0 2 ∈ S := lie_E _ _ _ ▸ S.lie_mem h01 h12
  have h10 : E 1 0 ∈ S := lie_E _ _ _ ▸ S.lie_mem h12 h20
  have h21 : E 2 1 ∈ S := lie_E _ _ _ ▸ S.lie_mem h20 h01
  refine eq_top_iff.2 fun x _ => ?_
  rw [eq_sum x]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (S.smul_mem _ h01) (S.smul_mem _ h02)) (S.smul_mem _ h10)) (S.smul_mem _ h12))
    (S.smul_mem _ h20)) (S.smul_mem _ h21)) (S.smul_mem _ (S.lie_mem h02 h20)))
    (S.smul_mem _ (S.lie_mem h12 h21))

/-- Elements of the fixed subalgebra commute. -/
theorem lie_line {x y : sl (Fin 3) ℂ} (hx : x ∈ line) (hy : y ∈ line) : ⁅x, y⁆ = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The generator of the fixed subalgebra. -/
def lineD : line := ⟨D, Submodule.mem_span_singleton_self D⟩

/-- The coordinate on the fixed subalgebra. -/
def coord : Dual ℂ line :=
  Matrix.entryLinearMap ℂ ℂ 0 0 ∘ₗ (sl (Fin 3) ℂ).incl.toLinearMap ∘ₗ line.incl.toLinearMap

/-- The coordinate of `D` is one. -/
theorem coord_lineD : coord lineD = 1 := by
  change D.1 0 0 = 1
  rw [val_D]
  simp

/-- A matrix unit is not zero. -/
theorem E_ne_zero {i j : Fin 3} (h : i ≠ j) : E i j h ≠ 0 := fun h0 => by
  have h1 : (E i j h).1 i j = 0 := congrArg (fun y : sl (Fin 3) ℂ => y.1 i j) h0
  rw [val_E, single_apply_same] at h1
  exact one_ne_zero h1

/-- The first eigenvector is not zero. -/
theorem E_add_ne_zero : E 0 1 + E 1 2 ≠ 0 := fun h0 => by
  have h1 : (E 0 1).1 0 1 + (E 1 2).1 0 1 = 0 := congrArg (fun y : sl (Fin 3) ℂ => y.1 0 1) h0
  simp [val_E] at h1

/-- The diagonal matrix is not zero. -/
theorem D_ne_zero : D ≠ 0 := fun h0 => by
  have h1 : D.1 0 0 = 0 := congrArg (fun y : sl (Fin 3) ℂ => y.1 0 0) h0
  simp [val_D] at h1

/-- The eigenvectors for `ω` are combinations of the two. -/
theorem eq_of_twist_eq_smul {x : sl (Fin 3) ℂ} (h : twist x = ω • x) :
    x = x.1 0 1 • (E 0 1 + E 1 2) + x.1 2 0 • E 2 0 := by
  have h2 := ω_sq
  have h' : ∀ i j, (twist x).1 i j = ω * x.1 i j := fun i j => by rw [h]; rfl
  rw [twist_apply] at h'
  have h00 : -x.1 2 2 = ω * x.1 0 0 := h' 0 0
  have h01 : ω * x.1 1 2 = ω * x.1 0 1 := h' 0 1
  have h02 : -ω ^ 2 * x.1 0 2 = ω * x.1 0 2 := h' 0 2
  have h10 : -ω ^ 2 * x.1 2 1 = ω * x.1 1 0 := h' 1 0
  have h11 : -x.1 1 1 = ω * x.1 1 1 := h' 1 1
  have h21 : -ω ^ 2 * x.1 1 0 = ω * x.1 2 1 := h' 2 1
  have h22 : -x.1 0 0 = ω * x.1 2 2 := h' 2 2
  have k10 : -ω * x.1 2 1 = x.1 1 0 := mul_left_cancel₀ ω_ne_zero (by linear_combination h10)
  have k21 : -ω * x.1 1 0 = x.1 2 1 := mul_left_cancel₀ ω_ne_zero (by linear_combination h21)
  have e12 : x.1 1 2 = x.1 0 1 := mul_left_cancel₀ ω_ne_zero h01
  have e02 : x.1 0 2 = 0 := by
    linear_combination (2 * ω - 1) / 3 * h02 + (2 * ω + 3) / 3 * x.1 0 2 * h2
  have e11 : x.1 1 1 = 0 := by linear_combination (ω - 2) / 3 * h11 + x.1 1 1 / 3 * h2
  have e10 : x.1 1 0 = 0 := by
    linear_combination (-(1 + ω) / 3) * (k10 - ω * k21) + x.1 1 0 * (2 + ω) / 3 * h2
  have e21 : x.1 2 1 = 0 := by rw [← k21, e10, mul_zero]
  have e00 : x.1 0 0 = 0 := by
    linear_combination (-(1 + ω) / 3) * (h22 - ω * h00) + x.1 0 0 * (2 + ω) / 3 * h2
  have e22 : x.1 2 2 = 0 := by rw [← neg_eq_zero, h00, e00, mul_zero]
  refine Subtype.ext ?_
  change x.1 = x.1 0 1 • ((E 0 1).1 + (E 1 2).1) + x.1 2 0 • (E 2 0).1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_E, e00, e02, e10, e11, e12, e21, e22]

/-- The first eigenvector has the eigenvalue `1` under `D`. -/
theorem lie_D_add : ⁅D, E 0 1 + E 1 2⁆ = E 0 1 + E 1 2 := Subtype.ext <| by
  change D.1 * ((E 0 1).1 + (E 1 2).1) - ((E 0 1).1 + (E 1 2).1) * D.1 = (E 0 1).1 + (E 1 2).1
  rw [val_D]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_E]

/-- The second eigenvector has the eigenvalue `-2` under `D`. -/
theorem lie_D_two_zero : ⁅D, E 2 0⁆ = (-2 : ℂ) • E 2 0 := Subtype.ext <| by
  change D.1 * (E 2 0).1 - (E 2 0).1 * D.1 = (-2 : ℂ) • (E 2 0).1
  rw [val_D]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_E]
  norm_num

/-- A linear map on the fixed subalgebra is determined by its value at `D`. -/
theorem line_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f f' : line →ₗ[ℂ] M}
    (h : f lineD = f' lineD) : f = f' := LinearMap.ext fun a => by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 a.2
  rw [show a = c • lineD from Subtype.ext hc.symm, map_smul, map_smul, h]

/-- The common eigenvectors of the fixed subalgebra are the eigenvectors of `D`. -/
theorem mem_iInf_eigenspace_iff {γ : Dual ℂ line} {x : sl (Fin 3) ℂ} :
    x ∈ ⨅ a : line, End.eigenspace (LieAlgebra.ad ℂ (sl (Fin 3) ℂ) a) (γ a) ↔
      ⁅D, x⁆ = γ lineD • x := by
  refine (Submodule.mem_iInf _).trans
    ⟨fun h => End.mem_eigenspace_iff.1 (h lineD), fun h a => End.mem_eigenspace_iff.2 ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 a.2
  rw [show a = c • lineD from Subtype.ext hc.symm]
  change ⁅c • D, x⁆ = _
  rw [smul_lie, h, map_smul, smul_smul, smul_eq_mul]

/-- The square length of a form on the fixed subalgebra. -/
theorem dualForm_line {B : LinearMap.BilinForm ℂ (sl (Fin 3) ℂ)} (hB : B D D ≠ 0)
    (γ δ : Dual ℂ line) : line.dualForm B γ δ = γ lineD * δ lineD / B D D := by
  let R := B.compl₁₂ (line.incl : line →ₗ[ℂ] sl (Fin 3) ℂ) (line.incl : line →ₗ[ℂ] sl (Fin 3) ℂ)
  have hv : ∀ γ : Dual ℂ line, R ((γ lineD / B D D) • lineD) = γ := fun γ => line_ext <| by
    change B ((γ lineD / B D D) • D) D = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hB]
  have hR : Function.Bijective R := by
    refine ⟨(injective_iff_map_eq_zero R).2 fun x hx => ?_, fun γ => ⟨_, hv γ⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 x.2
    have h : B x.1 D = 0 := LinearMap.congr_fun hx lineD
    rw [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_left hB] at h
    exact Subtype.ext (by rw [← hc, h, zero_smul]; rfl)
  have hs : ∀ γ : Dual ℂ line, (LinearEquiv.ofBijective R hR).symm γ = (γ lineD / B D D) • lineD :=
    fun γ => (LinearEquiv.symm_apply_eq _).2 (hv γ).symm
  change LinearMap.BilinForm.dualForm R γ δ = _
  rw [LinearMap.BilinForm.dualForm, dif_pos hR]
  change R ((LinearEquiv.ofBijective R hR).symm γ) ((LinearEquiv.ofBijective R hR).symm δ) = _
  rw [hs, hs]
  change B ((γ lineD / B D D) • D) ((δ lineD / B D D) • D) = _
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

end FurtherNotions.OuterExample

end
