/-
Elementary identities of the numbers that go with the parameters of a tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scale, conjugate and neighbours of an eigenvalue

The identities between `1 + η u`, the denominator of the shift, the step back `conj` and the
two neighbours `right` and `below` that the recursion and the walk rules share.

## Main definitions

* `TubaWenzl.Param.scale`, `TubaWenzl.Param.loopDen`: `1 + η u` and
  `2 u + η u ^ 2 + r⁻¹ (d - 1)`.
* `TubaWenzl.Param.transpose`: the parameters with `q` replaced by `-q⁻¹`, which exchanges the
  two neighbours and keeps `conj`, `scale` and `loopDen`.
-/

namespace TubaWenzl

namespace Param

universe u

variable {k : Type u} [Field k] (P : Param k)

/-- The number `1 + η u`. -/
def scale (u : k) : k := 1 + P.eta * u

/-- The number `2 u + η u ^ 2 + r⁻¹ (d - 1)`, the denominator in the shift. -/
def loopDen (u : k) : k := 2 * u + P.eta * u ^ 2 + (P.r : k)⁻¹ * (P.d - 1)

/-- The shift of `u` written through `scale` and `loopDen`. -/
theorem shift_eq (u : k) :
    P.shift u = (P.r : k)⁻¹ / P.scale u - P.scale u / P.loopDen u := rfl

/-- The relation of the parameters gives `η * (r⁻¹ * (d - 1)) = 1 - r⁻²`. -/
theorem eta_mul : P.eta * ((P.r : k)⁻¹ * (P.d - 1)) = 1 - ((P.r : k)⁻¹) ^ 2 := by
  have e : P.eta * (P.d - 1) = (P.r : k) - (P.r : k)⁻¹ := P.skein.symm
  have := mul_inv_cancel₀ P.r.ne_zero
  linear_combination (P.r : k)⁻¹ * e + this

/-- The square of the scale is `r⁻² + η * loopDen`. -/
theorem scale_sq (u : k) : P.scale u ^ 2 = ((P.r : k)⁻¹) ^ 2 + P.eta * P.loopDen u := by
  have := P.eta_mul
  simp only [scale, loopDen]
  linear_combination -this

/-- The scale does not vanish at a zero of `loopDen`. -/
theorem scale_ne_zero_of_loopDen {u : k} (h : P.loopDen u = 0) : P.scale u ≠ 0 := by
  intro e
  have := P.scale_sq u
  rw [e, h] at this
  exact pow_ne_zero 2 (inv_ne_zero P.r.ne_zero) (by linear_combination -this)

/-- The defining equation of `conj a`, cleared of the denominator `scale a`. -/
theorem scale_mul_conj {a : k} (h : P.scale a ≠ 0) :
    P.scale a * P.conj a = -(a + (P.r : k)⁻¹ * (P.d - 1)) :=
  mul_div_cancel₀ _ h

/-- The scale at `conj a` is `r⁻²` divided by the scale at `a`. -/
theorem scale_conj {a : k} (h : P.scale a ≠ 0) :
    P.scale (P.conj a) = ((P.r : k)⁻¹) ^ 2 / P.scale a := by
  rw [eq_div_iff h]
  have e1 := P.scale_mul_conj h
  have e2 := P.eta_mul
  simp only [scale] at e1 ⊢
  linear_combination P.eta * e1 - e2

/-- If the scale at `a` is non-zero, so is the scale at `conj a`. -/
theorem scale_conj_ne_zero {a : k} (h : P.scale a ≠ 0) : P.scale (P.conj a) ≠ 0 := by
  rw [P.scale_conj h]
  exact div_ne_zero (pow_ne_zero 2 (inv_ne_zero P.r.ne_zero)) h

/-- The difference `a - conj a` is `loopDen a / scale a`. -/
theorem sub_conj {a : k} (h : P.scale a ≠ 0) : a - P.conj a = P.loopDen a / P.scale a := by
  rw [eq_div_iff h]
  have e1 := P.scale_mul_conj h
  simp only [scale, loopDen] at e1 ⊢
  linear_combination -e1

/-- The value `a` is fixed by `conj` exactly when `loopDen a` vanishes. -/
theorem conj_eq_self_iff {a : k} (h : P.scale a ≠ 0) : P.conj a = a ↔ P.loopDen a = 0 := by
  rw [eq_comm, ← sub_eq_zero, P.sub_conj h, div_eq_zero_iff]
  exact ⟨fun e => e.resolve_right h, Or.inl⟩

/-- `conj` is an involution where the scale does not vanish. -/
theorem conj_conj {a : k} (h : P.scale a ≠ 0) : P.conj (P.conj a) = a := by
  have e1 := P.scale_mul_conj h
  have h' := P.scale_conj_ne_zero h
  rw [show P.conj (P.conj a) = -(P.conj a + (P.r : k)⁻¹ * (P.d - 1)) / P.scale (P.conj a) from rfl,
    div_eq_iff h']
  simp only [scale] at e1 ⊢
  linear_combination -e1

/-- The fractional linear map `conj` moves a difference to the difference with the conjugate. -/
theorem conj_sub {u y : k} (hu : P.scale u ≠ 0) (hy : P.scale y ≠ 0) :
    (P.conj u - y) * P.scale u = -((u - P.conj y) * P.scale y) := by
  have e1 := P.scale_mul_conj hu
  have e2 := P.scale_mul_conj hy
  simp only [scale] at e1 e2 ⊢
  linear_combination e1 - e2

/-- The step to the right neighbour multiplies the scale by `q²`. -/
theorem scale_right (a : k) : P.scale (P.right a) = (P.q : k) ^ 2 * P.scale a := by
  have := mul_inv_cancel₀ P.q.ne_zero
  simp only [scale, right, eta]
  linear_combination -this

/-- The step to the lower neighbour divides the scale by `q²`. -/
theorem scale_below (a : k) : P.scale (P.below a) = ((P.q : k) ^ 2)⁻¹ * P.scale a := by
  have := P.q.ne_zero
  simp only [scale, below, eta]
  field_simp
  ring

/-- The step below undoes the step to the right. -/
theorem below_right (a : k) : P.below (P.right a) = a := by
  have := P.q.ne_zero
  simp only [below, right]
  field_simp
  ring

/-- The step to the right undoes the step below. -/
theorem right_below (a : k) : P.right (P.below a) = a := by
  have := P.q.ne_zero
  simp only [below, right]
  field_simp
  ring

/-- `conj` turns the step to the right into the step below. -/
theorem conj_right {a : k} (h : P.scale a ≠ 0) : P.conj (P.right a) = P.below (P.conj a) := by
  have e1 := P.scale_mul_conj h
  have h' : P.scale (P.right a) ≠ 0 := by
    rw [P.scale_right]
    exact mul_ne_zero (pow_ne_zero 2 P.q.ne_zero) h
  refine mul_left_cancel₀ h' ?_
  rw [P.scale_mul_conj h', P.scale_right, mul_assoc, below, mul_add, mul_left_comm (P.scale a),
    e1]
  have e2 := P.eta_mul
  have hq := P.q.ne_zero
  simp only [scale, right, eta] at e2 ⊢
  field_simp
  ring

/-- `conj` turns the step below into the step to the right. -/
theorem conj_below {a : k} (h : P.scale a ≠ 0) : P.conj (P.below a) = P.right (P.conj a) := by
  have h' : P.scale (P.below a) ≠ 0 := by
    rw [P.scale_below]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 P.q.ne_zero)) h
  have := P.conj_right h'
  rw [P.right_below] at this
  rw [this, P.right_below]

/-- The two neighbours of a number, as a quadratic. -/
theorem sub_right_mul_sub_below (u a : k) :
    (u - P.right a) * (u - P.below a) = (u - a) ^ 2 - P.scale a * P.scale u := by
  have := P.q.ne_zero
  simp only [right, below, scale, eta]
  field_simp
  ring

/-! ### Exchanging the two neighbours -/

/-- The parameters with `q` replaced by `-q⁻¹`. -/
def transpose : Param k where
  q := -P.q⁻¹
  r := P.r
  d := P.d
  d_ne := P.d_ne
  skein := by
    rw [P.skein, Units.val_neg, Units.val_inv_eq_inv_val, inv_neg, inv_inv]
    ring

/-- Transposing keeps the parameter `r`. -/
@[simp] theorem transpose_r : P.transpose.r = P.r := rfl

/-- Transposing keeps the loop value `d`. -/
@[simp] theorem transpose_d : P.transpose.d = P.d := rfl

/-- Transposing replaces `q` by `-q⁻¹`. -/
theorem transpose_q : (P.transpose.q : k) = -(P.q : k)⁻¹ := by
  simp [transpose]

/-- Transposing keeps `η`. -/
@[simp] theorem transpose_eta : P.transpose.eta = P.eta := by
  simp only [eta, transpose_q, inv_neg, inv_inv]
  ring

/-- Transposing the parameters twice gives them back. -/
@[simp] theorem transpose_transpose : P.transpose.transpose = P := by
  cases P
  simp [transpose, inv_neg]

/-- The right neighbour for the transposed parameters is the lower neighbour for the given ones.
-/
theorem transpose_right (a : k) : P.transpose.right a = P.below a := by
  simp [right, below, transpose_q]

/-- The lower neighbour for the transposed parameters is the right neighbour for the given ones.
-/
theorem transpose_below (a : k) : P.transpose.below a = P.right a := by
  simp [right, below, transpose_q]

/-- Transposing keeps `conj`. -/
theorem transpose_conj (a : k) : P.transpose.conj a = P.conj a := by
  simp [conj]

/-- Transposing keeps the scale. -/
@[simp] theorem transpose_scale (a : k) : P.transpose.scale a = P.scale a := by
  simp [scale]

/-- Transposing keeps `loopDen`. -/
@[simp] theorem transpose_loopDen (a : k) : P.transpose.loopDen a = P.loopDen a := by
  simp [loopDen]

end Param

end TubaWenzl
