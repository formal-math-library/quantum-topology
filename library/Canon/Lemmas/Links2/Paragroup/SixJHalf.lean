/-
The `6j`-symbols with a spin `1/2`.
-/
import Canon.Lemmas.Checks.QuantumGroup.TetrahedralSymmetry

/-!
# The quantum `6j`-symbols with a spin `1/2`

When one of the six spins is `1/2`, Racah's sum has one term, and the symbol is a square root of a
quotient of products of quantum integers.  The other spins are given by natural numbers `p`, `q`,
`r`: the spins `(p + q) / 2`, `(p + r) / 2` and `(q + r) / 2` fulfil the triangle inequalities.

## Main results

* `QuantumGroup.SixJHalf.unitarySixJ_parallel`
* `QuantumGroup.SixJHalf.unitarySixJ_antiparallel`
-/

open Finset QuantumGroup Checks.TetrahedralSymmetry

namespace QuantumGroup.SixJHalf

/-- The quantum integer `[m]` at the level `N`. -/
noncomputable def sineInt (N m : ℕ) : ℝ :=
  Real.sin (Real.pi * m / N) / Real.sin (Real.pi / N)

theorem sineFactorial_succ (N m : ℕ) :
    sineFactorial N (m + 1) = sineFactorial N m * sineInt N (m + 1) := by
  rw [sineFactorial, prod_range_succ, ← sineFactorial, sineInt]
  push_cast
  rfl

theorem sineInt_pos {N m : ℕ} (h0 : 0 < m) (h : m < N) : 0 < sineInt N m := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h0.trans h
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  · rw [div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast h) Real.pi_pos
  · exact div_lt_self Real.pi_pos (by exact_mod_cast (show 1 < N by omega))

theorem sineFactorial_pos {N m : ℕ} (h : m < N) : 0 < sineFactorial N m := by
  induction m with
  | zero => simp [sineFactorial]
  | succ m ih =>
    rw [sineFactorial_succ]
    exact mul_pos (ih (by omega)) (sineInt_pos m.succ_pos h)

/-- The factor of a face with halved natural numbers. -/
theorem face_eq (fact : ℕ → ℝ) {x y z a b c : ℕ} (ha : a = x + y) (hb : b = x + z)
    (hc : c = y + z) :
    face fact (a / 2) (b / 2) (c / 2) = √(fact x * fact y * fact z / fact (x + y + z + 1)) := by
  subst ha hb hc
  have h1 : ((x + y : ℕ) : ℚ) / 2 + (x + z : ℕ) / 2 - (y + z : ℕ) / 2 = x := by push_cast; ring
  have h2 : ((x + y : ℕ) : ℚ) / 2 - (x + z : ℕ) / 2 + (y + z : ℕ) / 2 = y := by push_cast; ring
  have h3 : -(((x + y : ℕ) : ℚ) / 2) + (x + z : ℕ) / 2 + (y + z : ℕ) / 2 = z := by push_cast; ring
  have h4 : ((x + y : ℕ) : ℚ) / 2 + (x + z : ℕ) / 2 + (y + z : ℕ) / 2 = (x + y + z : ℕ) := by
    push_cast; ring
  rw [face, h1, h2, h3, h4]
  simp only [Nat.floor_natCast]

theorem floor_sum_three {a b c s : ℕ} (h : a + b + c = 2 * s) :
    ⌊(a : ℚ) / 2 + b / 2 + c / 2⌋₊ = s := by
  have h' : (a : ℚ) + b + c = 2 * s := by exact_mod_cast h
  rw [show (a : ℚ) / 2 + b / 2 + c / 2 = s by linarith, Nat.floor_natCast]

theorem floor_sum_four {a b c d s : ℕ} (h : a + b + c + d = 2 * s) :
    ⌊(a : ℚ) / 2 + b / 2 + c / 2 + d / 2⌋₊ = s := by
  have h' : (a : ℚ) + b + c + d = 2 * s := by exact_mod_cast h
  rw [show (a : ℚ) / 2 + b / 2 + c / 2 + d / 2 = s by linarith, Nat.floor_natCast]

/-- Racah's sum when it has one term. -/
theorem raSum_eq (fact : ℕ → ℝ) {t₀ t₁ t₂ t₃ q₀ q₁ q₂ z : ℕ}
    (hmax : max (max t₀ t₁) (max t₂ t₃) = z) (hmin : min q₀ (min q₁ q₂) = z) :
    raSum fact t₀ t₁ t₂ t₃ q₀ q₁ q₂ =
      (-1) ^ z * fact (z + 1) / (fact (z - t₀) * fact (z - t₁) * fact (z - t₂) * fact (z - t₃) *
        (fact (q₀ - z) * fact (q₁ - z) * fact (q₂ - z))) := by
  rw [raSum, hmax, hmin, Icc_self, sum_singleton]

theorem sineFactorial_zero (N : ℕ) : sineFactorial N 0 = 1 := by
  simp [sineFactorial]

theorem sineInt_one {N : ℕ} (h : 1 < N) : sineInt N 1 = 1 := by
  have h1 := sineInt_pos one_pos h
  rw [sineInt, Nat.cast_one, mul_one] at h1 ⊢
  exact div_self fun h0 => by simp [h0] at h1

/-- The product of four square roots that occurs in both cases. -/
theorem sqrt_identity {P Q R S A C u v x y z w : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (hS : 0 < S) (hA : 0 < A) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ε : ℝ) :
    √(P * Q * R / S) * √(Q * P * (R * u) / (S * v)) * √(A / (A * x * y)) * √(C / (C * z * w)) *
      (ε * (S * v) / (Q * P * R)) = ε * √(u * v / (x * y * (z * w))) := by
  have h : P * Q * R / S * (Q * P * (R * u) / (S * v)) * (A / (A * x * y)) * (C / (C * z * w)) =
      (P * Q * R / (S * v)) ^ 2 * (u * v / (x * y * (z * w))) := by
    field_simp
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  field_simp

/-- The symbol when `a` and `c` both grow by `1 / 2`. -/
theorem unitarySixJ_parallel {N p q r : ℕ} (h : p + q + r + 2 < N) {k a b c d : ℕ} (hk : k = p + q)
    (ha : a = p + r) (hc : c = q + r) (hb : b = a + 1) (hd : d = c + 1) :
    unitarySixJ N ![k / 2, a / 2, c / 2, 1 / 2, d / 2, b / 2] = (-1) ^ (p + q + r + 1) *
      √(sineInt N (r + 1) * sineInt N (p + q + r + 2) /
        (sineInt N (a + 1) * sineInt N (a + 2) * (sineInt N (c + 1) * sineInt N (c + 2)))) := by
  have h1 : (1 : ℚ) / 2 = ((1 : ℕ) : ℚ) / 2 := by norm_num
  rw [unitarySixJ, racahFormula_eq]
  simp only [Matrix.cons_val]
  rw [h1, face_eq _ hk ha hc, face_eq _ (x := q) (y := p) (z := r + 1) (by omega) (by omega)
    (by omega), face_eq _ (x := 0) (y := 1) (z := a) (by omega) (by omega) (by omega),
    face_eq _ (x := 1) (y := 0) (z := c) (by omega) (by omega) (by omega),
    floor_sum_three (s := p + q + r) (by omega), floor_sum_three (s := p + q + r + 1) (by omega),
    floor_sum_three (s := a + 1) (by omega), floor_sum_three (s := c + 1) (by omega),
    floor_sum_four (s := p + q + r + 1) (by omega), floor_sum_four (s := p + q + r + 1) (by omega),
    floor_sum_four (s := a + c + 1) (by omega),
    raSum_eq _ (z := p + q + r + 1) (by omega) (by omega)]
  have e1 : p + q + r + 1 - (p + q + r) = 1 := by omega
  have e2 : p + q + r + 1 - (a + 1) = q := by omega
  have e3 : p + q + r + 1 - (c + 1) = p := by omega
  have e4 : a + c + 1 - (p + q + r + 1) = r := by omega
  have e5 : q + p + (r + 1) + 1 = p + q + r + 1 + 1 := by omega
  have e6 : 0 + 1 + a + 1 = a + 1 + 1 := by omega
  have e7 : 1 + 0 + c + 1 = c + 1 + 1 := by omega
  have f1 : sineFactorial N 1 = 1 := by
    rw [sineFactorial_succ, sineFactorial_zero, one_mul, sineInt_one (by omega)]
  rw [e1, e2, e3, e4, e5, e6, e7, Nat.sub_self, sineFactorial_zero, f1]
  simp only [sineFactorial_succ N (p + q + r + 1), sineFactorial_succ N (a + 1),
    sineFactorial_succ N a, sineFactorial_succ N (c + 1), sineFactorial_succ N c,
    sineFactorial_succ N r, one_mul, mul_one]
  exact sqrt_identity (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega))
    (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega))
    (sineFactorial_pos (by omega)) (sineInt_pos (by omega) (by omega))
    (sineInt_pos (by omega) (by omega)) (sineInt_pos (by omega) (by omega))
    (sineInt_pos (by omega) (by omega)) (sineInt_pos (by omega) (by omega))
    (sineInt_pos (by omega) (by omega)) _

/-- The product of four square roots that occurs in the second case. -/
theorem sqrt_identity' {P Q R S A C u v x y z w : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (hS : 0 < S) (hA : 0 < A) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (ε : ℝ) :
    √(P * (Q * v) * R / S) * √(Q * (P * u) * R / S) * √(A / (A * x * y)) * √(C / (C * z * w)) *
      (ε * S / (Q * P * R)) = ε * √(u * v / (x * y * (z * w))) := by
  have h : P * (Q * v) * R / S * (Q * (P * u) * R / S) * (A / (A * x * y)) * (C / (C * z * w)) =
      (P * Q * R / S) ^ 2 * (u * v / (x * y * (z * w))) := by
    field_simp
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  field_simp

/-- The symbol when `a` grows and `c` falls by `1 / 2`. -/
theorem unitarySixJ_antiparallel {N p q r : ℕ} (h : p + q + r + 2 < N) {k a b c d : ℕ}
    (hk : k = p + q + 1) (ha : a = p + r) (hd : d = q + r) (hb : b = a + 1) (hc : c = d + 1) :
    unitarySixJ N ![k / 2, a / 2, c / 2, 1 / 2, d / 2, b / 2] = (-1) ^ (p + q + r + 1) *
      √(sineInt N (p + 1) * sineInt N (q + 1) /
        (sineInt N (a + 1) * sineInt N (a + 2) * (sineInt N (d + 1) * sineInt N (d + 2)))) := by
  have h1 : (1 : ℚ) / 2 = ((1 : ℕ) : ℚ) / 2 := by norm_num
  rw [unitarySixJ, racahFormula_eq]
  simp only [Matrix.cons_val]
  rw [h1, face_eq _ (x := p) (y := q + 1) (z := r) (by omega) (by omega) (by omega),
    face_eq _ (x := q) (y := p + 1) (z := r) (by omega) (by omega) (by omega),
    face_eq _ (x := 0) (y := 1) (z := a) (by omega) (by omega) (by omega),
    face_eq _ (x := 0) (y := 1) (z := d) (by omega) (by omega) (by omega),
    floor_sum_three (s := p + q + r + 1) (by omega),
    floor_sum_three (s := p + q + r + 1) (by omega),
    floor_sum_three (s := a + 1) (by omega), floor_sum_three (s := d + 1) (by omega),
    floor_sum_four (s := p + q + r + 1) (by omega), floor_sum_four (s := p + q + r + 2) (by omega),
    floor_sum_four (s := a + d + 1) (by omega),
    raSum_eq _ (z := p + q + r + 1) (by omega) (by omega)]
  have e1 : p + q + r + 2 - (p + q + r + 1) = 1 := by omega
  have e2 : p + q + r + 1 - (a + 1) = q := by omega
  have e3 : p + q + r + 1 - (d + 1) = p := by omega
  have e4 : a + d + 1 - (p + q + r + 1) = r := by omega
  have e5 : q + (p + 1) + r + 1 = p + q + r + 1 + 1 := by omega
  have e6 : p + (q + 1) + r + 1 = p + q + r + 1 + 1 := by omega
  have e7 : 0 + 1 + a + 1 = a + 1 + 1 := by omega
  have e8 : 0 + 1 + d + 1 = d + 1 + 1 := by omega
  have f1 : sineFactorial N 1 = 1 := by
    rw [sineFactorial_succ, sineFactorial_zero, one_mul, sineInt_one (by omega)]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, Nat.sub_self, sineFactorial_zero, f1]
  simp only [sineFactorial_succ N (a + 1), sineFactorial_succ N a, sineFactorial_succ N (d + 1),
    sineFactorial_succ N d, sineFactorial_succ N p, sineFactorial_succ N q, one_mul, mul_one]
  exact sqrt_identity' (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega))
    (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega)) (sineFactorial_pos (by omega))
    (sineFactorial_pos (by omega)) (sineInt_pos (by omega) (by omega))
    (sineInt_pos (by omega) (by omega)) (sineInt_pos (by omega) (by omega))
    (sineInt_pos (by omega) (by omega)) (sineInt_pos (by omega) (by omega))
    (sineInt_pos (by omega) (by omega)) _

/-- The value of a cell in the connection of spin `k / 2`. -/
noncomputable def cell (N k a b c d : ℕ) : ℝ :=
  √(sineInt N (b + 1) * sineInt N (c + 1)) *
    unitarySixJ N ![k / 2, a / 2, c / 2, 1 / 2, d / 2, b / 2]

/-- The cell turned by half a turn. -/
theorem cell_turn (N k a b c d : ℕ) : cell N k d c b a = cell N k a b c d := by
  rw [cell, cell, unitarySixJ, unitarySixJ, mul_comm (sineInt N (c + 1)), ← racahFormula_swap₁,
    ← racahFormula_swap₃]

/-- The mirrored cell. -/
theorem cell_mirror (N k a b c d : ℕ) :
    √(sineInt N (b + 1) * sineInt N (c + 1)) * cell N k b a d c =
      √(sineInt N (a + 1) * sineInt N (d + 1)) * cell N k a b c d := by
  rw [cell, cell, unitarySixJ, unitarySixJ, ← racahFormula_swap₃]
  ring

variable {N p q r : ℕ}

/-- A cell in which both labels grow from left to right. -/
theorem cell_up_up (h : p + q + r + 2 < N) :
    cell N (p + q) (p + r) (p + r + 1) (q + r) (q + r + 1) = (-1) ^ (p + q + r + 1) *
      √(sineInt N (r + 1) * sineInt N (p + q + r + 2) /
        (sineInt N (p + r + 1) * sineInt N (q + r + 2))) := by
  rw [cell, unitarySixJ_parallel h rfl rfl rfl rfl rfl, mul_left_comm]
  have h1 := sineInt_pos (N := N) (m := p + r + 1) (by omega) (by omega)
  have h2 := sineInt_pos (N := N) (m := p + r + 2) (by omega) (by omega)
  have h3 := sineInt_pos (N := N) (m := q + r + 1) (by omega) (by omega)
  have h4 := sineInt_pos (N := N) (m := q + r + 2) (by omega) (by omega)
  rw [← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp

/-- A cell in which the upper label grows and the lower label falls. -/
theorem cell_up_down (h : p + q + r + 2 < N) :
    cell N (p + q + 1) (p + r) (p + r + 1) (q + r + 1) (q + r) = (-1) ^ (p + q + r + 1) *
      √(sineInt N (p + 1) * sineInt N (q + 1) /
        (sineInt N (p + r + 1) * sineInt N (q + r + 1))) := by
  rw [cell, unitarySixJ_antiparallel h rfl rfl rfl rfl rfl, mul_left_comm]
  have h1 := sineInt_pos (N := N) (m := p + r + 1) (by omega) (by omega)
  have h2 := sineInt_pos (N := N) (m := p + r + 2) (by omega) (by omega)
  have h3 := sineInt_pos (N := N) (m := q + r + 1) (by omega) (by omega)
  have h4 := sineInt_pos (N := N) (m := q + r + 2) (by omega) (by omega)
  rw [← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp

/-- The value of a cell from that of the mirrored one. -/
theorem cell_eq_of_mirror {k a b c d : ℕ} (ha : a + 1 < N) (hb : b + 1 < N) (hc : c + 1 < N)
    (hd : d + 1 < N) {x ε : ℝ}
    (h : cell N k b a d c = ε * √(x / (sineInt N (b + 1) * sineInt N (c + 1)))) :
    cell N k a b c d = ε * √(x / (sineInt N (a + 1) * sineInt N (d + 1))) := by
  have h1 := sineInt_pos (N := N) a.succ_pos ha
  have h2 := sineInt_pos (N := N) b.succ_pos hb
  have h3 := sineInt_pos (N := N) c.succ_pos hc
  have h4 := sineInt_pos (N := N) d.succ_pos hd
  have h5 := (Real.sqrt_pos.2 (mul_pos h1 h4)).ne'
  rw [← mul_right_inj' h5, ← cell_mirror, h, mul_left_comm, mul_left_comm _ ε,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]

/-- A cell in which both labels fall. -/
theorem cell_down_down (h : p + q + r + 2 < N) :
    cell N (p + q) (p + r + 1) (p + r) (q + r + 1) (q + r) = (-1) ^ (p + q + r + 1) *
      √(sineInt N (r + 1) * sineInt N (p + q + r + 2) /
        (sineInt N (p + r + 2) * sineInt N (q + r + 1))) :=
  cell_eq_of_mirror (by omega) (by omega) (by omega) (by omega)
    (cell_up_up h)

/-- A cell in which the upper label falls and the lower label grows. -/
theorem cell_down_up (h : p + q + r + 2 < N) :
    cell N (p + q + 1) (p + r + 1) (p + r) (q + r) (q + r + 1) = (-1) ^ (p + q + r + 1) *
      √(sineInt N (p + 1) * sineInt N (q + 1) /
        (sineInt N (p + r + 2) * sineInt N (q + r + 2))) :=
  cell_eq_of_mirror (by omega) (by omega) (by omega) (by omega)
    (cell_up_down h)

/-- The addition formula that makes the connection unitary. -/
theorem sineInt_mul_add (N x y z : ℕ) : sineInt N z * sineInt N (x + y + z) +
    sineInt N x * sineInt N y = sineInt N (x + z) * sineInt N (y + z) := by
  have h (m : ℝ) : Real.pi * m / N = m * (Real.pi / N) := by ring
  simp only [sineInt, h, Nat.cast_add, add_mul, Real.sin_add, Real.cos_add, div_mul_div_comm]
  rw [← add_div]
  congr 1
  linear_combination (-Real.sin (x * (Real.pi / N)) * Real.sin (y * (Real.pi / N))) *
    Real.sin_sq_add_cos_sq (z * (Real.pi / N))

/-- Spin `0`. -/
theorem cell_zero {a b : ℕ} (ha : a + 1 < N) (hb : b + 1 < N) (h : a + 1 = b ∨ b + 1 = a) :
    cell N 0 a b a b = (-1) ^ max a b := by
  have h1 {r : ℕ} (h : r + 2 < N) : cell N 0 r (r + 1) r (r + 1) = (-1) ^ (r + 1) := by
    have h1 := sineInt_pos (N := N) (m := r + 1) (by omega) (by omega)
    have h2 := sineInt_pos (N := N) (m := r + 2) (by omega) (by omega)
    have h3 := cell_up_up (N := N) (p := 0) (q := 0) (r := r) (by omega)
    simp only [zero_add] at h3
    rw [h3, div_self (by positivity), Real.sqrt_one, mul_one]
  rcases h with rfl | rfl
  · rw [h1 hb, max_eq_right (Nat.le_succ a)]
  · rw [cell_turn, h1 ha, max_eq_left (Nat.le_succ b)]

/-- Spin `1 / 2`: the path around the cell goes along an edge and back, both ways. -/
theorem cell_one_back {a : ℕ} (h : a + 2 < N) :
    cell N 1 a (a + 1) (a + 1) a = (-1) ^ (a + 1) / sineInt N (a + 1) := by
  have h1 := sineInt_pos (N := N) (m := a + 1) (by omega) (by omega)
  have h2 := cell_up_down (N := N) (p := 0) (q := 0) (r := a) (by omega)
  simp only [zero_add, sineInt_one (show 1 < N by omega), one_mul] at h2
  rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul_self h1.le, mul_one_div]

theorem cell_one_back' {a : ℕ} (h : a + 2 < N) :
    cell N 1 (a + 1) a a (a + 1) = (-1) ^ (a + 1) / sineInt N (a + 2) := by
  have h1 := sineInt_pos (N := N) (m := a + 2) (by omega) (by omega)
  have h2 := cell_down_up (N := N) (p := 0) (q := 0) (r := a) (by omega)
  simp only [zero_add, sineInt_one (show 1 < N by omega), one_mul] at h2
  rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul_self h1.le, mul_one_div]

/-- Spin `1 / 2`: both ways around the cell are the same straight path. -/
theorem cell_one_straight {a : ℕ} (h : a + 3 < N) :
    cell N 1 a (a + 1) (a + 1) (a + 2) = (-1) ^ a := by
  have h1 := sineInt_pos (N := N) (m := a + 1) (by omega) (by omega)
  have h3 := sineInt_pos (N := N) (m := a + 3) (by omega) (by omega)
  have h2 := cell_up_up (N := N) (p := 0) (q := 1) (r := a) (by omega)
  rw [show 0 + 1 = 1 by rfl, show 1 + a = a + 1 by omega, show 0 + a = a by omega] at h2
  rw [h2, div_self (by positivity), Real.sqrt_one, mul_one, pow_add, pow_add]
  norm_num

/-- Spin `1 / 2`: the two ways around the cell go along different edges and back. -/
theorem cell_one_turn {a : ℕ} (h : a + 3 < N) : cell N 1 (a + 1) (a + 2) a (a + 1) =
    (-1) ^ a * √(sineInt N (a + 1) * sineInt N (a + 3)) / sineInt N (a + 2) := by
  have h1 := sineInt_pos (N := N) (m := a + 1) (by omega) (by omega)
  have h4 := sineInt_pos (N := N) (m := a + 2) (by omega) (by omega)
  have h3 := sineInt_pos (N := N) (m := a + 3) (by omega) (by omega)
  have h2 := cell_up_up (N := N) (p := 1) (q := 0) (r := a) (by omega)
  rw [show 1 + 0 = 1 by rfl, show 1 + a = a + 1 by omega, show 0 + a = a by omega] at h2
  rw [h2, Real.sqrt_div (by positivity), Real.sqrt_mul_self h4.le, pow_add, pow_add]
  ring

end QuantumGroup.SixJHalf
