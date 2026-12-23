import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric

/-!
# One-parameter subgroups of `SL(2, ℂ)` used for the frame flow

`SL(2, ℂ)` acts simply transitively on the orthonormal frames of hyperbolic three-space up to the
centre. Right multiplication by `flow t` is the frame flow, by `rot θ` the rotation of a frame about
its first vector, and `lower`, `upper` give the two horospherical translations, contracted and
expanded by the flow.
-/

noncomputable section

open scoped MatrixGroups
open Matrix Complex

namespace Hyperbolic.FrameFlow

/-- The group `SL(2, ℂ)`. -/
abbrev G : Type := SL(2, ℂ)

/-- The frame flow element `diag(e^{t/2}, e^{-t/2})`. -/
def flow (t : ℝ) : G :=
  ⟨!![cexp ((t : ℂ) / 2), 0; 0, cexp (-((t : ℂ) / 2))], by simp [det_fin_two, ← Complex.exp_add]⟩

/-- The rotation `diag(e^{iθ/2}, e^{-iθ/2})` about the flow direction. -/
def rot (θ : ℝ) : G :=
  ⟨!![cexp (θ * I / 2), 0; 0, cexp (-(θ * I / 2))], by simp [det_fin_two, ← Complex.exp_add]⟩

/-- The lower unitriangular element with entry `z`. -/
def lower (z : ℂ) : G :=
  ⟨!![1, 0; z, 1], by simp [det_fin_two]⟩

/-- The upper unitriangular element with entry `z`. -/
def upper (z : ℂ) : G :=
  ⟨!![1, z; 0, 1], by simp [det_fin_two]⟩

/-- The diagonal Lie algebra element `diag(1/2, -1/2)`. -/
def hMat : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -(1 / 2)]

/-- The upper nilpotent Lie algebra element. -/
def eMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The lower nilpotent Lie algebra element. -/
def fMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Conjugation of a matrix by a group element. -/
def conjMat (g : G) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) * X * ((g⁻¹ : G) : Matrix (Fin 2) (Fin 2) ℂ)

@[simp] lemma coe_flow (t : ℝ) :
    (flow t : Matrix (Fin 2) (Fin 2) ℂ) = !![cexp ((t : ℂ) / 2), 0; 0, cexp (-((t : ℂ) / 2))] :=
  rfl

@[simp] lemma coe_rot (θ : ℝ) :
    (rot θ : Matrix (Fin 2) (Fin 2) ℂ) = !![cexp (θ * I / 2), 0; 0, cexp (-(θ * I / 2))] :=
  rfl

@[simp] lemma coe_lower (z : ℂ) : (lower z : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; z, 1] := rfl

@[simp] lemma coe_upper (z : ℂ) : (upper z : Matrix (Fin 2) (Fin 2) ℂ) = !![1, z; 0, 1] := rfl

/-- The flow is a one-parameter group. -/
lemma flow_add (s t : ℝ) : flow (s + t) = flow s * flow t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- The rotations form a one-parameter group. -/
lemma rot_add (s t : ℝ) : rot (s + t) = rot s * rot t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- The lower translations form a copy of `ℂ`. -/
lemma lower_add (z w : ℂ) : lower (z + w) = lower z * lower w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- The upper translations form a copy of `ℂ`. -/
lemma upper_add (z w : ℂ) : upper (z + w) = upper z * upper w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, add_comm]

@[simp] lemma flow_zero : flow 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma rot_zero : rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma lower_zero : lower 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma upper_zero : upper 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma flow_neg (t : ℝ) : flow (-t) = (flow t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← flow_add, neg_add_cancel, flow_zero])

lemma rot_neg (t : ℝ) : rot (-t) = (rot t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rot_add, neg_add_cancel, rot_zero])

lemma lower_neg (z : ℂ) : lower (-z) = (lower z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← lower_add, neg_add_cancel, lower_zero])

lemma upper_neg (z : ℂ) : upper (-z) = (upper z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← upper_add, neg_add_cancel, upper_zero])

/-- The flow contracts lower translations. -/
lemma flow_mul_lower (t : ℝ) (z : ℂ) :
    flow t * lower z = lower (Real.exp (-t) * z) * flow t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, ← Complex.exp_add]
  ring_nf

/-- Lower translations pass the flow with the factor `e^t`. -/
lemma lower_mul_flow (t : ℝ) (z : ℂ) :
    lower z * flow t = flow t * lower (Real.exp t * z) := by
  rw [flow_mul_lower, ← mul_assoc (Real.exp (-t) : ℂ), ← ofReal_mul, ← Real.exp_add]
  simp

/-- Rotations rotate lower translations. -/
lemma rot_mul_lower (θ : ℝ) (z : ℂ) :
    rot θ * lower z = lower (cexp (-(θ * I)) * z) * rot θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, ← Complex.exp_add]
  ring_nf

/-- Rotations commute with the flow. -/
lemma rot_mul_flow (θ t : ℝ) : rot θ * flow t = flow t * rot θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, mul_comm]

/-- The conjugation action is a group action. -/
lemma conjMat_mul (g k : G) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjMat (g * k) X = conjMat g (conjMat k X) := by
  simp [conjMat, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, mul_assoc]

/-- The flow fixes the diagonal direction. -/
lemma conjMat_flow_hMat (c : ℂ) (t : ℝ) : conjMat (flow t) (c • hMat) = c • hMat := by
  rw [conjMat, ← flow_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMat, mul_apply, Fin.sum_univ_two, mul_right_comm _ (c * _), ← Complex.exp_add, neg_div]

/-- The flow multiplies the upper direction by `e^t`. -/
lemma conjMat_flow_eMat (c : ℂ) (t : ℝ) :
    conjMat (flow t) (c • eMat) = (Real.exp t : ℝ) • (c • eMat) := by
  rw [conjMat, ← flow_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMat, mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, ← Complex.exp_add, neg_div, neg_neg, add_halves]

/-- The flow multiplies the lower direction by `e^{-t}`. -/
lemma conjMat_flow_fMat (c : ℂ) (t : ℝ) :
    conjMat (flow t) (c • fMat) = (Real.exp (-t) : ℝ) • (c • fMat) := by
  rw [conjMat, ← flow_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fMat, mul_apply, Fin.sum_univ_two]
  rw [mul_right_comm, ← Complex.exp_add]
  ring_nf

/-- Rotations fix the diagonal direction. -/
lemma conjMat_rot_hMat (c : ℂ) (θ : ℝ) : conjMat (rot θ) (c • hMat) = c • hMat := by
  rw [conjMat, ← rot_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMat, mul_apply, Fin.sum_univ_two, mul_right_comm _ (c * _), ← Complex.exp_add, neg_div]

/-- Conjugation of the upper direction by a lower translation. -/
lemma conjMat_lower_inv_eMat (c z : ℂ) :
    conjMat (lower z)⁻¹ (c • eMat) =
      c • eMat + (2 * c * z) • hMat - (c * z ^ 2) • fMat := by
  rw [conjMat, inv_inv, ← lower_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMat, hMat, fMat, mul_apply, Fin.sum_univ_two] <;> ring

lemma continuous_lower : Continuous lower :=
  continuous_induced_rng.mpr <| continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma continuous_upper : Continuous upper :=
  continuous_induced_rng.mpr <| continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma continuous_flow : Continuous flow :=
  continuous_induced_rng.mpr <| continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma continuous_rot : Continuous rot :=
  continuous_induced_rng.mpr <| continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The big cell: an element with non-zero upper left entry is a lower translation, a diagonal
element and an upper translation. -/
lemma eq_lower_mul_flow_mul_rot_mul_upper (g : G) (h : g.1 0 0 ≠ 0) :
    g = lower (g.1 1 0 / g.1 0 0) *
      (flow (2 * (Complex.log (g.1 0 0)).re) * rot (2 * (Complex.log (g.1 0 0)).im)) *
        upper (g.1 0 1 / g.1 0 0) := by
  have hexp : cexp ((2 * (Complex.log (g.1 0 0)).re : ℝ) / 2) *
      cexp ((2 * (Complex.log (g.1 0 0)).im : ℝ) * I / 2) = g.1 0 0 := by
    rw [← Complex.exp_add]
    nth_rw 3 [← Complex.exp_log h]
    congr 1
    conv_rhs => rw [← re_add_im (Complex.log (g.1 0 0))]
    push_cast
    ring
  have hexp' : cexp (-(((2 * (Complex.log (g.1 0 0)).re : ℝ) : ℂ) / 2)) *
      cexp (-(((2 * (Complex.log (g.1 0 0)).im : ℝ) : ℂ) * I / 2)) = (g.1 0 0)⁻¹ := by
    rw [Complex.exp_neg, Complex.exp_neg, ← mul_inv, hexp]
  have hdet := g.2
  rw [det_fin_two] at hdet
  ext i j
  simp only [SpecialLinearGroup.coe_mul, coe_lower, coe_flow, coe_rot, coe_upper]
  simp only [mul_fin_two, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, hexp, hexp']
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
  · field_simp
  · field_simp
    linear_combination hdet

end Hyperbolic.FrameFlow
