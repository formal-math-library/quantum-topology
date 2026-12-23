/-
The pentagon equation of the anyon models SU(2)_k.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Checks.QuantumGroup.TetrahedralSymmetry
import Canon.Lemmas.Checks.TuraevViro.Pentagon
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.QuantumSl2.VerlindePositivity
import Canon.Published2.AnyonModel.SU2

/-!
# The pentagon equation of `SU(2)_k`

The F-symbols of `SU(2)_k` are, up to signs and square roots, the weights of coloured tetrahedra at
`A = e^{πi/(2(k + 2))}`.  The identity of Biedenharn and Elliott becomes the pentagon equation.

* `Published2.AnyonModel.su2F_pentagon`
-/

namespace Published2.AnyonModel

open QuantumGroup TuraevViro Checks.TuraevViroMoves Checks.TetrahedralSymmetry Finset

/-- The root of unity `e^{πi/(2r)}`. -/
private noncomputable def root (r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * r : ℕ))) (Complex.exp_ne_zero _)

/-- The quantum integers at the root of unity are the quotients of sines. -/
private theorem qInt_root {r : ℕ} (hr : 2 ≤ r) (n : ℤ) : QuantumGroup.qInt (root r ^ 2) n =
    ((Real.sin (n * (Real.pi / r)) / Real.sin (Real.pi / r) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < r := by positivity
  refine qInt_eq_sin_div_sin _ _ ?_ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by exact_mod_cast hr))).ne' n
  rw [Units.val_pow_eq_pow_val, root, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- The quantum factorials at the root of unity. -/
private theorem qFactorial_root {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    QuantumGroup.qFactorial (root r ^ 2) n = (sineFactorial r n : ℂ) := by
  rw [QuantumGroup.qFactorial, sineFactorial, Complex.ofReal_prod]
  refine prod_congr rfl fun m _ ↦ ?_
  rw [qInt_root hr]
  congr 3
  push_cast
  ring

/-- The quantum dimension is the weight of an edge up to sign. -/
private theorem loop_root {k : ℕ} (a : Fin (k + 1)) :
    loop (root (k + 2)) a = (-1) ^ (a : ℕ) * (su2Dim k a : ℂ) := by
  rw [loop, qInt_root (by omega), su2Dim]
  congr 4
  · push_cast
    ring
  · push_cast
    ring

/-- The factor of a face of three colours. -/
private noncomputable def delta (k a b c : ℕ) : ℝ :=
  face (sineFactorial (k + 2)) (a / 2) (b / 2) (c / 2)

/-- The weight of a triangle of three colours. -/
private noncomputable def tr (k a b c : ℕ) : ℂ :=
  tri (root (k + 2)) (k + 2) a b c

/-- The weight of a tetrahedron of six colours. -/
private noncomputable def tet (k a b c d e f : ℕ) : ℂ :=
  tetra (root (k + 2)) (k + 2) a b c d e f

variable {k : ℕ}

private theorem tr_rotate (a b c : ℕ) : tr k a b c = tr k b c a :=
  tri_rotate _ _ _

private theorem tr_swap (a b c : ℕ) : tr k a b c = tr k b a c :=
  tri_swap _ _ _

private theorem tet_swap01 (a b c d e f : ℕ) : tet k a b c d e f = tet k a c b d f e :=
  tetra_swap01 _ _ _ _ _ _

private theorem tet_swap12 (a b c d e f : ℕ) : tet k a b c d e f = tet k b a c e d f :=
  tetra_swap12 _ _ _ _ _ _

private theorem tet_swap23 (a b c d e f : ℕ) : tet k a b c d e f = tet k a f e d c b :=
  tetra_swap23 _ _ _ _ _ _

private theorem tet_swap03 (a b c d e f : ℕ) : tet k a b c d e f = tet k e d c b a f :=
  tetra_swap03 _ _ _ _ _ _

/-- The quantum factorials are not negative. -/
private theorem sineFactorial_nonneg {r n : ℕ} (hn : n ≤ r) : 0 ≤ sineFactorial r n := by
  refine prod_nonneg fun m hm ↦ ?_
  have hm' : m + 1 ≤ r := by have := mem_range.1 hm; omega
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self Real.pi_pos.le h1))
  rw [div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm') Real.pi_pos.le

/-- The sign of an admissible triple. -/
private def sgn (a b c : ℕ) : ℂ :=
  (-1) ^ ((a + b + c) / 2)

/-- The square of the factor of a face is the weight of the triangle up to sign. -/
private theorem sgn_mul_delta_sq {a b c : ℕ} (h : Admissible (k + 2) a b c) :
    sgn a b c * (delta k a b c : ℂ) ^ 2 = tr k a b c := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  have e1 : ⌊(a : ℚ) / 2 - b / 2 + c / 2⌋₊ = (a + c - b) / 2 := by
    rw [← floor_half_add_sub]
    congr 1
    ring
  have e2 : ⌊-((a : ℚ) / 2) + b / 2 + c / 2⌋₊ = (b + c - a) / 2 := by
    rw [← floor_half_add_sub]
    congr 1
    ring
  have e3 : ⌊(a : ℚ) / 2 + b / 2 + c / 2⌋₊ = (a + b + c) / 2 := by
    rw [show (a : ℚ) / 2 + b / 2 + c / 2 = ((a + b + c : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  rw [delta, face, floor_half_add_sub, e1, e2, e3, ← Complex.ofReal_pow, Real.sq_sqrt, tr, tri,
    if_pos h, faceSymbol, add_comm c a, sgn]
  · simp only [qFactorial_root (r := k + 2) (by omega)]
    push_cast
    ring
  · exact div_nonneg (mul_nonneg (mul_nonneg (sineFactorial_nonneg (by omega))
      (sineFactorial_nonneg (by omega))) (sineFactorial_nonneg (by omega)))
      (sineFactorial_nonneg (by omega))

/-- The factor of a face does not see an exchange of colours. -/
private theorem delta_swap (a b c : ℕ) : delta k b a c = delta k a b c :=
  face_swap _ _ _ _

/-- The factor of a face does not see a cyclic change of the colours. -/
private theorem delta_rotate (a b c : ℕ) : delta k b c a = delta k a b c := by
  rw [delta, face_swap', face_swap, delta]

/-- The alternating sum of Racah's formula in doubled spins. -/
private theorem raSum_eq {r : ℕ} (hr : 2 ≤ r) (a b c d e f : ℕ) :
    (raSum (sineFactorial r) ⌊(a / 2 + b / 2 + c / 2 : ℚ)⌋₊ ⌊(a / 2 + e / 2 + f / 2 : ℚ)⌋₊
      ⌊(d / 2 + b / 2 + f / 2 : ℚ)⌋₊ ⌊(d / 2 + e / 2 + c / 2 : ℚ)⌋₊
      ⌊(a / 2 + b / 2 + d / 2 + e / 2 : ℚ)⌋₊ ⌊(a / 2 + c / 2 + d / 2 + f / 2 : ℚ)⌋₊
      ⌊(b / 2 + c / 2 + e / 2 + f / 2 : ℚ)⌋₊ : ℂ) = sixJ (root r) a b c d e f := by
  have h3 (x y z : ℕ) : ⌊(x / 2 + y / 2 + z / 2 : ℚ)⌋₊ = (x + y + z) / 2 := by
    rw [show (x : ℚ) / 2 + y / 2 + z / 2 = ((x + y + z : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  have h4 (x y z w : ℕ) : ⌊(x / 2 + y / 2 + z / 2 + w / 2 : ℚ)⌋₊ = (x + y + z + w) / 2 := by
    rw [show (x : ℚ) / 2 + y / 2 + z / 2 + w / 2 = ((x + y + z + w : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  simp only [h3, h4, raSum, sixJ, qFactorial_root hr, Complex.ofReal_sum]
  rw [add_comm d b, add_right_comm d e c, add_comm d c, min_assoc]
  refine sum_congr rfl fun z _ ↦ ?_
  push_cast
  ring

/-- The quantum dimensions are positive. -/
theorem su2Dim_pos (a : Fin (k + 1)) : 0 < su2Dim k a := by
  have h := a.is_lt
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  · rw [div_lt_iff₀ (by positivity), mul_comm]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ h) Real.pi_pos
  · exact div_lt_self Real.pi_pos (by exact_mod_cast Nat.one_lt_succ_succ k)

/-- The square root of a quantum dimension. -/
private theorem sqrt_sq (a : Fin (k + 1)) : (√(su2Dim k a) : ℂ) ^ 2 = su2Dim k a := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (su2Dim_pos a).le]

/-- The factor of a face does not see an exchange of the last two colours. -/
private theorem delta_swap_right (a b c : ℕ) : delta k a c b = delta k a b c :=
  face_swap' _ _ _ _

/-- The sign does not see an exchange of the last two colours. -/
private theorem sgn_swap_right (a b c : ℕ) : sgn a c b = sgn a b c := by
  rw [sgn, add_right_comm, sgn]

/-- The sign of the F-symbols. -/
private theorem sgn_eq {r a b c u e : ℕ} (h₁ : Admissible r a b e) (h₂ : Admissible r e c u) :
    ((-1) ^ ((a + b + c + u) / 2) : ℂ) = (-1) ^ e * (sgn a b e * sgn e c u) := by
  rw [sgn, sgn, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  have e₁ := Nat.even_iff.1 h₁.2.2.2.2.2.2.1
  have e₂ := Nat.even_iff.1 h₂.2.2.2.2.2.2.1
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- The F-symbols are the weights of tetrahedra, up to signs and square roots. -/
private theorem su2F_eq {a b c u e f : Fin (k + 1)} (h₁ : Admissible (k + 2) a b e)
    (h₂ : Admissible (k + 2) e c u) (h₃ : Admissible (k + 2) b c f)
    (h₄ : Admissible (k + 2) a f u) :
    su2F k a b c u e f = (-1) ^ (e : ℕ) * (sgn a b e * sgn e c u) *
      (√(su2Dim k e) * √(su2Dim k f)) *
        (delta k a b e * delta k e c u * delta k b c f * delta k a f u) * tet k a b e c u f := by
  rw [su2F, if_pos ⟨h₁, h₂, h₃, h₄⟩, unitarySixJ, racahFormula_eq, tet, tetra,
    if_pos ⟨h₁, h₄.swap_right, h₃, h₂⟩, ← raSum_eq (by omega), Real.sqrt_mul (su2Dim_pos e).le,
    ← delta_rotate _ c, ← delta_swap b, ← sgn_eq h₁ h₂]
  simp only [Matrix.cons_val, delta]
  rw [← face_swap' _ (a / 2 : ℚ) (f / 2)]
  push_cast
  ring

variable (k) in
/-- The quantum integers up to `k + 1` at the root of unity do not vanish. -/
private theorem qIntNeZero : QIntNeZero (root (k + 2) ^ 2) (k + 2) :=
  qIntNeZero_of_isPrimitiveRoot_four_mul
    (IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp _ (by omega)))

/-- The identity of Biedenharn and Elliott at the root of unity. -/
private theorem sum_tet (u w y p a b u' w' z : ℕ) : ∑ x : Fin (k + 1), loop (root (k + 2)) x *
    (tet k u p a x u' z * tet k w p b x w' z * tet k y a b x w' u' *
      (tr k p z x * tr k a u' x * tr k b w' x)) =
        tet k u w y b a p * tet k u w y w' u' z * tr k u w y := by
  have hr : QuantumGroup.qInt (root (k + 2) ^ 2) ((k + 2 : ℕ) : ℤ) = 0 := by
    rw [qInt_root (by omega), Int.cast_natCast, mul_div_cancel₀ _ (by positivity), Real.sin_pi,
      zero_div, Complex.ofReal_zero]
  have h := isPentagon (qIntNeZero k) hr z u w y p a b u' w'
  rwa [show k + 2 - 1 = k + 1 from rfl, Finset.sum_range] at h

variable (k) in
/-- The F-symbols of `SU(2)_k` satisfy the pentagon equation. -/
theorem su2F_pentagon :
    Anyon.Pentagon (su2N k) (su2F k) := by
  intro x y z w u p q s t h₁ h₂ h₃ h₄ h₅ h₆
  let C : ℂ := (-1) ^ (p : ℕ) * (-1) ^ (q : ℕ) * (sgn x y p * sgn p z q * sgn q w u) *
    (√(su2Dim k p) * √(su2Dim k q) * √(su2Dim k s) * √(su2Dim k t)) *
    (delta k x y p * delta k p z q * delta k q w u * delta k x s u * delta k y t s * delta k z w t)
  trans C * (tet k p t u s x y * tet k p t u w q z * tr k p t u)
  · split_ifs with h
    · rw [su2F_eq h₁ h h₅ h₄, su2F_eq h₂ h₃ h₆ h, ← sgn_mul_delta_sq h,
        (by rw [tet_swap23, tet_swap03] : tet k x y p t u s = tet k p t u s x y),
        (by rw [tet_swap23] : tet k p z q w u t = tet k p t u w q z)]
      ring
    · rw [tr, tri, if_neg (show ¬Admissible (k + 2) p t u from h), mul_zero, mul_zero]
  · rw [← sum_tet p t u y x s q w z, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · obtain ⟨h₇, h₈, h₉⟩ := h
      rw [su2F_eq h₇ h₉ h₆ h₅, su2F_eq h₈ h₃ h₉ h₄, su2F_eq h₁ h₂ h₇ h₈, loop_root, ← sqrt_sq r,
        (by rw [tet_swap23, tet_swap12] : tet k y z r w s t = tet k t y s r w z),
        (by rw [tet_swap01, tet_swap23, tet_swap12] : tet k x r q w u s = tet k u x s r w q),
        (by rw [tet_swap01, tet_swap12, tet_swap01] : tet k x y p z q r = tet k p y x r q z),
        ← sgn_mul_delta_sq h₇, tr_swap x, tr_rotate q, ← sgn_mul_delta_sq h₈, tr_rotate s,
        tr_swap w, ← sgn_mul_delta_sq h₉]
      ring
    · by_contra h'
      simp only [mul_eq_zero, not_or, ← ne_eq] at h'
      obtain ⟨⟨h₇, h₈⟩, h₉⟩ := h'.2.2.2
      exact h ⟨admissible_of_tri_ne_zero h₇, (admissible_of_tri_ne_zero h₈).swap_right,
        (admissible_of_tri_ne_zero h₉).rotate.rotate.swap_right⟩

/-- Every label occurs in its product with the vacuum. -/
private theorem admissible_zero (a : Fin (k + 1)) : Admissible (k + 2) 0 a a := by
  have h := a.is_lt
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨a, by omega⟩, by omega⟩

/-- The factor of a face with the vacuum. -/
private theorem sqrt_mul_delta (a : Fin (k + 1)) : (√(su2Dim k a) * delta k 0 a a : ℂ) = 1 := by
  have h₁ : loop (root (k + 2)) a * tr k a 0 a = 1 :=
    loop_mul_tri_zero (qIntNeZero k) (by omega)
  rw [tr_swap, loop_root, ← sgn_mul_delta_sq (admissible_zero a), ← sqrt_sq, sgn, zero_add,
    ← two_mul, Nat.mul_div_cancel_left _ two_pos] at h₁
  have h₂ : ((-1) ^ (a : ℕ) * (-1) ^ (a : ℕ) : ℂ) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have h₃ : (√(su2Dim k a) * delta k 0 a a) ^ 2 = 1 := by
    have : ((√(su2Dim k a) * delta k 0 a a : ℂ)) ^ 2 = 1 := by
      linear_combination h₁ - (√(su2Dim k a) * delta k 0 a a : ℂ) ^ 2 * h₂
    exact_mod_cast this
  exact_mod_cast (pow_eq_one_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    two_ne_zero).1 h₃

/-- The sign of a triple with the vacuum. -/
private theorem sgn_zero (a : ℕ) : (-1) ^ a * sgn 0 a a = 1 := by
  rw [sgn, zero_add, ← two_mul, Nat.mul_div_cancel_left _ two_pos, ← mul_pow, neg_mul_neg, one_mul,
    one_pow]

/-- The weight of a tetrahedron with an edge of the colour `0`. -/
private theorem sgn_mul_delta_sq_mul_tet {a b c : ℕ} (h : Admissible (k + 2) a b c) :
    sgn a b c * (delta k a b c : ℂ) ^ 2 * tet k a b c b a 0 = 1 := by
  rw [sgn_mul_delta_sq h]
  exact tri_mul_tetra_zero (qIntNeZero k) h

/-- The F-symbols are `1` when the first particle is the vacuum. -/
theorem su2F_zero_left {b c u : Fin (k + 1)} (h : su2N k b c u) :
    su2F k 0 b c u b u = 1 := by
  have e := sgn_mul_delta_sq_mul_tet h.swap_right
  rw [delta_swap, ← delta_rotate, sgn, add_right_comm, ← sgn] at e
  rw [su2F_eq (admissible_zero b) h h (admissible_zero u), Fin.val_zero,
    (by rw [tet_swap12, tet_swap23] : tet k 0 b b c u u = tet k b u c u b 0)]
  trans ((-1) ^ (b : ℕ) * sgn 0 b b) * (√(su2Dim k b) * delta k 0 b b) *
    (√(su2Dim k u) * delta k 0 u u) * (sgn b c u * (delta k b c u : ℂ) ^ 2 * tet k b u c u b 0)
  · ring
  · rw [sgn_zero, sqrt_mul_delta, sqrt_mul_delta, e, one_mul, one_mul, one_mul]

/-- The F-symbols are `1` when the middle particle is the vacuum. -/
theorem su2F_zero_mid {a c u : Fin (k + 1)} (h : su2N k a c u) :
    su2F k a 0 c u a c = 1 := by
  rw [su2F_eq (admissible_zero a).rotate.swap_right h (admissible_zero c) h, Fin.val_zero,
    (by rw [tet_swap23] : tet k a 0 a c u c = tet k a c u c a 0)]
  trans ((-1) ^ (a : ℕ) * sgn 0 a a) * (√(su2Dim k a) * delta k 0 a a) *
    (√(su2Dim k c) * delta k 0 c c) * (sgn a c u * (delta k a c u : ℂ) ^ 2 * tet k a c u c a 0)
  · rw [delta_swap a 0, sgn, sgn, sgn, add_comm (a : ℕ) 0]
    ring
  · rw [sgn_zero, sqrt_mul_delta, sqrt_mul_delta, sgn_mul_delta_sq_mul_tet h, one_mul, one_mul,
      one_mul]

/-- The F-symbols are `1` when the last particle is the vacuum. -/
theorem su2F_zero_right {a b u : Fin (k + 1)} (h : su2N k a b u) :
    su2F k a b 0 u u b = 1 := by
  have e := sgn_mul_delta_sq_mul_tet h.rotate
  rw [delta_rotate, sgn, ← add_rotate, ← sgn] at e
  rw [su2F_eq h (admissible_zero u).rotate.swap_right (admissible_zero b).rotate.swap_right h,
    Fin.val_zero, (by rw [tet_swap12, tet_swap01] : tet k a b u 0 u b = tet k b u a u b 0)]
  trans ((-1) ^ (u : ℕ) * sgn 0 u u) * (√(su2Dim k u) * delta k 0 u u) *
    (√(su2Dim k b) * delta k 0 b b) * (sgn a b u * (delta k a b u : ℂ) ^ 2 * tet k b u a u b 0)
  · rw [delta_swap u 0, delta_swap b 0, sgn, sgn, sgn, add_comm (u : ℕ) 0]
    ring
  · rw [sgn_zero, sqrt_mul_delta, sqrt_mul_delta, e, one_mul, one_mul, one_mul]

/-- The quantum dimension of the vacuum is `1`. -/
theorem su2Dim_zero : su2Dim k 0 = 1 := by
  have h : Real.sin (Real.pi / (k + 2)) ≠ 0 := fun h ↦ (su2Dim_pos (0 : Fin (k + 1))).ne' (by
    rw [su2Dim, h, div_zero])
  rw [su2Dim, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, div_self h]

/-- The F-symbol of four equal particles whose pairs have the charge of the vacuum is the inverse of
the quantum dimension, up to the Frobenius–Schur indicator `(-1) ^ a`. -/
theorem su2F_self (a : Fin (k + 1)) : su2F k a a a a 0 0 = (-1) ^ (a : ℕ) / su2Dim k a := by
  have h := admissible_zero a
  have e := sgn_mul_delta_sq_mul_tet h.rotate
  have hd := su2Dim_zero (k := k)
  have ha : (su2Dim k a : ℂ) ≠ 0 := by exact_mod_cast (su2Dim_pos a).ne'
  have hs : sgn 0 a a = (-1) ^ (a : ℕ) := by
    rw [sgn, zero_add, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
  rw [su2F_eq h.rotate h h.rotate h.rotate.swap_right, Fin.val_zero, hd, eq_div_iff ha, ← sqrt_sq a,
    delta_swap 0 a, Real.sqrt_one, Complex.ofReal_one]
  trans sgn 0 a a * (√(su2Dim k a) * delta k 0 a a) ^ 2 *
    (sgn a a 0 * (delta k a a 0 : ℂ) ^ 2 * tet k a a 0 a a 0)
  · ring
  · rw [e, sqrt_mul_delta, hs, one_pow, mul_one, mul_one]

/-- The F-symbols of the particles in the opposite order. -/
theorem su2F_symm (a b c u e f : Fin (k + 1)) : su2F k c b a u f e = su2F k a b c u e f := by
  have h₀ {a b c : Fin (k + 1)} (h : su2N k a b c) : su2N k b a c :=
    h.swap_right.rotate.rotate
  refine if_congr ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₀ h₃, h₀ h₄, h₀ h₁, h₀ h₂⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₀ h₃, h₀ h₄, h₀ h₁, h₀ h₂⟩⟩ ?_ rfl
  rw [unitarySixJ, racahFormula_swap₁, racahFormula_swap₂, racahFormula_swap₁, racahFormula_swap₃,
    racahFormula_swap₂, racahFormula_swap₁, mul_comm (su2Dim k f),
    show (c + b + a + u : ℕ) = a + b + c + u by omega, unitarySixJ]

/-- The sum over the labels of the trees `a (b c)` in the orthogonality relation. -/
private theorem sum_eq {a b c u e e' : Fin (k + 1)} (h₁ : su2N k a b e)
    (h₂ : su2N k e c u) (h₁' : su2N k a b e')
    (h₂' : su2N k e' c u) :
    ∑ f, su2F k a b c u e f * su2F k a b c u e' f = (-1) ^ ((a + b + c + u : ℕ) / 2) *
      ((-1) ^ (e : ℕ) * (sgn a b e * sgn e c u) * ((-1) ^ (e' : ℕ) * (sgn a b e' * sgn e' c u)) *
        (√(su2Dim k e) * √(su2Dim k e')) *
          (delta k a b e * delta k e c u * (delta k a b e' * delta k e' c u))) *
      (tet k 0 e e' b a a * tet k 0 e e' c u u * tr k 0 e e') := by
  rw [← sum_tet 0 e e' a a b u c u, mul_sum]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [(by rw [tet_swap12, tet_swap23] : tet k 0 a a f u u = tet k a u f u a 0)]
  by_cases h : su2N k b c f ∧ su2N k a f u
  · obtain ⟨h₃, h₄⟩ := h
    have hs : ((-1) ^ ((a + b + c + u : ℕ) / 2) * (-1) ^ (f : ℕ) * (sgn b c f * sgn a f u) : ℂ) =
        1 := by
      have e₁ := Nat.even_iff.1 h₃.2.2.2.2.2.2.1
      have e₂ := Nat.even_iff.1 h₄.2.2.2.2.2.2.1
      rw [sgn, sgn, ← pow_add, ← pow_add, ← pow_add, neg_one_pow_eq_one_iff_even (by norm_num),
        Nat.even_iff]
      omega
    rw [su2F_eq h₁ h₂ h₃ h₄, su2F_eq h₁' h₂' h₃ h₄, loop_root, ← sqrt_sq f, ← sgn_mul_delta_sq h₃,
      (by rw [tet_swap01, tet_swap12] : tet k a b e c u f = tet k e a b f c u),
      (by rw [tet_swap01, tet_swap12] : tet k a b e' c u f = tet k e' a b f c u)]
    have ht : tr k a u f * tet k a u f u a 0 = 1 :=
      tri_mul_tetra_zero (qIntNeZero k) h₄.swap_right
    have hT := sgn_mul_delta_sq h₄.swap_right
    rw [delta_swap_right, sgn_swap_right] at hT
    let X : ℂ := (-1) ^ (e : ℕ) * (sgn a b e * sgn e c u) * ((-1) ^ (e' : ℕ) *
      (sgn a b e' * sgn e' c u)) * (√(su2Dim k e) * √(su2Dim k e')) * (√(su2Dim k f) : ℂ) ^ 2 *
        (delta k a b e * delta k e c u * (delta k a b e' * delta k e' c u)) *
          (delta k b c f : ℂ) ^ 2 * (tet k e a b f c u * tet k e' a b f c u)
    linear_combination -((-1) ^ ((a + b + c + u : ℕ) / 2) * (-1) ^ (f : ℕ) * sgn b c f * X) *
      (tr k a u f * ht - hT) - X * (delta k a f u : ℂ) ^ 2 * hs
  · rw [su2F, if_neg fun h' ↦ h h'.2.2, zero_mul]
    by_contra h'
    simp only [zero_eq_mul, mul_eq_zero, not_or, ← ne_eq] at h'
    obtain ⟨⟨h₄, -⟩, h₃⟩ := h'.2.2.2
    exact h ⟨admissible_of_tri_ne_zero h₃, (admissible_of_tri_ne_zero h₄).swap_right⟩

/-- The matrices of F-symbols are orthogonal. -/
theorem sum_su2F_mul_su2F (a b c u e e' : Fin (k + 1)) :
    ∑ f, su2F k a b c u e f * su2F k a b c u e' f =
      if e = e' ∧ su2N k a b e ∧ su2N k e c u then 1 else 0 := by
  by_cases h : su2N k a b e ∧ su2N k e c u
  swap
  · rw [if_neg fun h' ↦ h h'.2]
    exact sum_eq_zero fun f _ ↦ by rw [su2F, if_neg fun h' ↦ h ⟨h'.1, h'.2.1⟩, zero_mul]
  by_cases h' : su2N k a b e' ∧ su2N k e' c u
  swap
  · rw [if_neg fun h₀ ↦ h' (by rw [← h₀.1]; exact h)]
    exact sum_eq_zero fun f _ ↦ by
      rw [su2F.eq_1 k a b c u e', if_neg fun h₀ ↦ h' ⟨h₀.1, h₀.2.1⟩, mul_zero]
  rw [sum_eq h.1 h.2 h'.1 h'.2]
  by_cases he : e = e'
  · subst he
    have e₁ := sgn_mul_delta_sq_mul_tet h.1.swap_right
    have e₂ := sgn_mul_delta_sq_mul_tet h.2.swap_right
    have e₃ (n : ℕ) : ((-1) ^ n * (-1) ^ n : ℂ) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [delta_swap_right, sgn_swap_right] at e₁ e₂
    rw [if_pos ⟨rfl, h⟩, sgn_eq h.1 h.2, ← sgn_mul_delta_sq (admissible_zero e),
      (by rw [tet_swap03, tet_swap01] : tet k 0 e e b a a = tet k a e b e a 0),
      (by rw [tet_swap12, tet_swap23] : tet k 0 e e c u u = tet k e u c u e 0)]
    trans ((-1) ^ (e : ℕ) * (-1) ^ (e : ℕ)) * (sgn a b e * sgn a b e) * (sgn e c u * sgn e c u) *
      ((-1) ^ (e : ℕ) * sgn 0 e e) * (√(su2Dim k e) * delta k 0 e e) ^ 2 *
      (sgn a b e * (delta k a b e : ℂ) ^ 2 * tet k a e b e a 0) *
      (sgn e c u * (delta k e c u : ℂ) ^ 2 * tet k e u c u e 0)
    · ring
    · rw [e₁, e₂, sgn_zero, sqrt_mul_delta, e₃, sgn, sgn, e₃, e₃]
      ring
  · have h0 : tr k 0 e e' = 0 := if_neg fun h₀ ↦ he (Fin.ext (by
      have := h₀.2.2.2.1
      have := h₀.2.2.2.2.2.1
      omega))
    rw [h0, mul_zero, mul_zero, if_neg fun h₀ ↦ he h₀.1]

end Published2.AnyonModel
