/-
The quantum 6j-symbol at a root of unity as the value of a spin network.
-/
import Canon.Lemmas.Links2.Paragroup.SixJHalf
import Canon.Lemmas.Links2.Proofs.StrandShift.Tetrahedron
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.QuantumSl2.VerlindePositivity

/-!
# The quantum `6j`-symbol is the value of a tetrahedral network

Racah's formula with quantum factorials at the root `q = e^{πi/r}` is `N / √|t₁ t₂ t₃ t₄|`, where
`N` is the value of the closed tetrahedral network of Jones–Wenzl idempotents whose colours are the
doubled spins, and `t₁`, `t₂`, `t₃`, `t₄` are the values of the trihedral networks at its nodes.

## Main results

* `FurtherNotions.QuantumSixJ.tet_eq_unitarySixJ`: the same for the closed formulas of the two values.
* `FurtherNotions.QuantumSixJ.netClosure_eq_unitarySixJ`: the values of the networks.
-/

namespace FurtherNotions.QuantumSixJ

open QuantumGroup Checks.TetrahedralSymmetry Finset TuraevViro

variable {r : ℕ} {A : ℂˣ}

/-- The quantum integers at the root of unity are quotients of sines. -/
theorem qInt_eq (hr : 2 ≤ r) (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I)) (n : ℤ) :
    QuantumGroup.qInt (A ^ 2) n =
      ((Real.sin (n * (Real.pi / r)) / Real.sin (Real.pi / r) : ℝ) : ℂ) :=
  have h0 : (0 : ℝ) < r := by positivity
  qInt_eq_sin_div_sin (A ^ 2) (Real.pi / r) (by simpa using hA)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by exact_mod_cast hr))).ne' n

/-- The quantum factorials at the root of unity. -/
theorem qFactorial_eq (hr : 2 ≤ r) (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I))
    (n : ℕ) : QuantumGroup.qFactorial (A ^ 2) n = (sineFactorial r n : ℂ) := by
  rw [QuantumGroup.qFactorial, sineFactorial, Complex.ofReal_prod]
  refine prod_congr rfl fun m _ ↦ ?_
  rw [qInt_eq hr hA]
  congr 3
  push_cast
  ring

/-- The quantum integers below the level do not vanish. -/
theorem qInt_ne_zero (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I)) {d : ℕ}
    (h0 : 0 < d) (hd : d < r) : QuantumGroup.qInt (A ^ 2) (d : ℤ) ≠ (0 : ℂ) := by
  have h := QuantumGroup.SixJHalf.sineInt_pos h0 hd
  rw [QuantumGroup.SixJHalf.sineInt, mul_comm, mul_div_assoc] at h
  rw [qInt_eq (by omega) hA, Complex.ofReal_ne_zero]
  exact h.ne'

/-- The factor of a face of three doubled spins. -/
theorem face_eq (F : ℕ → ℝ) (a b c : ℕ) : face F (a / 2) (b / 2) (c / 2) =
    √(F ((a + b - c) / 2) * F ((c + a - b) / 2) * F ((b + c - a) / 2) /
      F ((a + b + c) / 2 + 1)) := by
  have e1 : ⌊(a : ℚ) / 2 - b / 2 + c / 2⌋₊ = (c + a - b) / 2 := by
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
  rw [face, floor_half_add_sub, e1, e2, e3]

/-- The absolute value of the trihedral coefficient. -/
theorem norm_theta (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I)) {a b c : ℕ}
    (h : Admissible r a b c) : ‖theta A a b c‖ =
      sineFactorial r ((a + b - c) / 2) * sineFactorial r ((c + a - b) / 2) *
        sineFactorial r ((b + c - a) / 2) * sineFactorial r ((a + b + c) / 2 + 1) /
        (sineFactorial r a * sineFactorial r b * sineFactorial r c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hr : 2 ≤ r := by omega
  have e {n : ℕ} (hn : n < r) : ‖QuantumGroup.qFactorial (A ^ 2) n‖ = sineFactorial r n := by
    rw [qFactorial_eq hr hA, Complex.norm_real,
      Real.norm_of_nonneg (QuantumGroup.SixJHalf.sineFactorial_pos hn).le]
  rw [theta, norm_div]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [e (by omega), e (by omega), e (by omega), e (by omega), e (by omega), e (by omega),
    e (by omega)]
  ring

/-- The square roots of the faces and of the trihedral coefficients together are a quotient. -/
theorem sqrt_mul_sqrt {P₁ P₂ P₃ P₄ S₁ S₂ S₃ S₄ a b c d e f : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hP₃ : 0 < P₃) (hP₄ : 0 < P₄) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hS₃ : 0 < S₃) (hS₄ : 0 < S₄)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    √(P₁ / S₁) * √(P₂ / S₂) * √(P₃ / S₃) * √(P₄ / S₄) *
      √(P₁ * S₁ / (a * b * c) * (P₂ * S₂ / (a * e * f)) * (P₃ * S₃ / (b * d * f)) *
        (P₄ * S₄ / (c * d * e))) = P₁ * P₂ * P₃ * P₄ / (a * b * c * d * e * f) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (show 0 ≤ P₁ * P₂ * P₃ * P₄ / (a * b * c * d * e * f) by positivity)]
  congr 1
  field_simp

/-- The symbol and the tetrahedral coefficient. -/
theorem tet_eq_unitarySixJ (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I))
    {i j k l m n : ℕ} (h₁ : Admissible r i j k) (h₂ : Admissible r i m n)
    (h₃ : Admissible r j l n) (h₄ : Admissible r k l m) :
    tet A i j k l m n = ((unitarySixJ r ![i / 2, j / 2, k / 2, l / 2, m / 2, n / 2] *
      √(‖theta A i j k‖ * ‖theta A i m n‖ * ‖theta A j l n‖ * ‖theta A k l m‖) : ℝ) : ℂ) := by
  have hr : 2 ≤ r := by have := h₁.1; omega
  have e3 (x y z : ℕ) : ⌊(x / 2 + y / 2 + z / 2 : ℚ)⌋₊ = (x + y + z) / 2 := by
    rw [show (x : ℚ) / 2 + y / 2 + z / 2 = ((x + y + z : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  have e4 (x y z w : ℕ) : ⌊(x / 2 + y / 2 + z / 2 + w / 2 : ℚ)⌋₊ = (x + y + z + w) / 2 := by
    rw [show (x : ℚ) / 2 + y / 2 + z / 2 + w / 2 = ((x + y + z + w : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  rw [norm_theta hA h₁, norm_theta hA h₂, norm_theta hA h₃, norm_theta hA h₄, unitarySixJ,
    racahFormula_eq]
  simp only [Matrix.cons_val]
  rw [face_swap _ (j / 2 : ℚ) (l / 2), ← face_swap' _ (l / 2 : ℚ) (m / 2),
    face_swap _ (k / 2 : ℚ) (l / 2)]
  simp only [face_eq, e3, e4]
  rw [mul_right_comm]
  obtain ⟨-, -, -, -, -, -, ⟨s₁, g₁⟩, -⟩ := id h₁
  obtain ⟨-, -, -, -, -, -, ⟨s₂, g₂⟩, -⟩ := id h₂
  obtain ⟨-, -, -, -, -, -, ⟨s₃, g₃⟩, -⟩ := id h₃
  obtain ⟨-, -, -, -, -, -, ⟨s₄, g₄⟩, -⟩ := id h₄
  have hF {x : ℕ} (hx : x < r) := QuantumGroup.SixJHalf.sineFactorial_pos hx
  simp only [Admissible] at h₁ h₂ h₃ h₄
  rw [sqrt_mul_sqrt (mul_pos (mul_pos (hF (by omega)) (hF (by omega))) (hF (by omega)))
    (mul_pos (mul_pos (hF (by omega)) (hF (by omega))) (hF (by omega)))
    (mul_pos (mul_pos (hF (by omega)) (hF (by omega))) (hF (by omega)))
    (mul_pos (mul_pos (hF (by omega)) (hF (by omega))) (hF (by omega)))
    (hF (by omega)) (hF (by omega)) (hF (by omega)) (hF (by omega)) (hF (by omega))
    (hF (by omega)) (hF (by omega)) (hF (by omega)) (hF (by omega)) (hF (by omega))]
  simp only [tet, raSum, qFactorial_eq hr hA, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val, min_assoc]
  rw [show (i + j + l + m) / 2 - (i + j + k) / 2 = (l + m - k) / 2 by omega,
    show (i + k + l + n) / 2 - (i + j + k) / 2 = (l + n - j) / 2 by omega,
    show (j + k + m + n) / 2 - (i + j + k) / 2 = (m + n - i) / 2 by omega,
    show (i + j + l + m) / 2 - (i + m + n) / 2 = (j + l - n) / 2 by omega,
    show (i + k + l + n) / 2 - (i + m + n) / 2 = (k + l - m) / 2 by omega,
    show (j + k + m + n) / 2 - (i + m + n) / 2 = (j + k - i) / 2 by omega,
    show (i + j + l + m) / 2 - (j + l + n) / 2 = (i + m - n) / 2 by omega,
    show (i + k + l + n) / 2 - (j + l + n) / 2 = (k + i - j) / 2 by omega,
    show (j + k + m + n) / 2 - (j + l + n) / 2 = (m + k - l) / 2 by omega,
    show (i + j + l + m) / 2 - (k + l + m) / 2 = (i + j - k) / 2 by omega,
    show (i + k + l + n) / 2 - (k + l + m) / 2 = (n + i - m) / 2 by omega,
    show (j + k + m + n) / 2 - (k + l + m) / 2 = (n + j - l) / 2 by omega]
  rw [add_comm l j, add_comm (l + m) k, ← add_assoc k]
  push_cast
  congr 1
  · congr 1
    ring
  · exact sum_congr rfl fun z _ ↦ by ring

variable {B : Type*} [Ring B] [Algebra ℂ B] {δ : ℂ} (S : Canon.StrandShift δ B)

/-- The closed trihedral network of Jones–Wenzl idempotents with the colours `a`, `b`, `c`. -/
noncomputable def trihedron (q : ℂˣ) (a b c : ℕ) : B :=
  S.arcCap c * (S.mergeOf q a b c * S.forkOf q a b c) * S.arcCup c

/-- The value of a trihedral network is the trihedral coefficient. -/
theorem eq_theta [Nontrivial B] (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I))
    (hδ : δ = -QuantumGroup.qInt (A ^ 2) 2) {a b c : ℕ} (h : Admissible r a b c) {t : ℂ}
    (ht : trihedron S (A ^ 2) a b c = t • 1) : t = theta A a b c := by
  have hr : 2 ≤ r := by have := h.1; omega
  have h' := S.thetaClosure_eq_thetaCoefficient (q := A ^ 2)
    (hδ.trans (congrArg _ (qInt_natCast_eq_other _ 2)))
    (fun d h0 hd ↦ qInt_natCast_eq_other (A ^ 2) d ▸ qInt_ne_zero hA h0 hd) hr
    ((admissible_iff_other hr ..).1 h)
  have e : t = Canon.thetaCoefficient (A ^ 2) a b c :=
    smul_left_injective ℂ one_ne_zero (ht.symm.trans h')
  rw [e, ← theta_eq_other, theta, theta, add_comm b c, add_comm b a, add_comm c a,
    show c + b + a = a + b + c by omega]
  ring

/-- **The quantum `6j`-symbol is the normalised value of a tetrahedral network**: the value of the
network is the symbol times `√|t₁ t₂ t₃ t₄|`, where `t₁`, `t₂`, `t₃`, `t₄` are the values of the
trihedral networks at its nodes.  The networks consist of Jones–Wenzl idempotents at `q = e^{πi/r}`,
in any algebra with a strand shift and the loop value `-[2]`, and their colours are the doubled
spins. -/
theorem netClosure_eq_unitarySixJ (hA : (A : ℂ) ^ 2 = Complex.exp (Real.pi / r * Complex.I))
    (hδ : δ = -QuantumGroup.qInt (A ^ 2) 2) {i j k l m n : ℕ} (h₁ : Admissible r i j k)
    (h₂ : Admissible r i m n) (h₃ : Admissible r j l n) (h₄ : Admissible r k l m)
    {t₁ t₂ t₃ t₄ : ℂ} (ht₁ : trihedron S (A ^ 2) i j k = t₁ • 1)
    (ht₂ : trihedron S (A ^ 2) i m n = t₂ • 1) (ht₃ : trihedron S (A ^ 2) j l n = t₃ • 1)
    (ht₄ : trihedron S (A ^ 2) k l m = t₄ • 1) :
    S.netClosure (A ^ 2) i j k l m n =
      ((unitarySixJ r ![i / 2, j / 2, k / 2, l / 2, m / 2, n / 2] *
        √‖t₁ * t₂ * t₃ * t₄‖ : ℝ) : ℂ) • 1 := by
  nontriviality B
  rw [Published2.Links.StrandShift.netClosure_eq_tet S hδ (fun d h0 hd ↦ qInt_ne_zero hA h0 hd)
    h₁ h₃ h₂ h₄, tet_eq_unitarySixJ hA h₁ h₂ h₃ h₄, eq_theta S hA hδ h₁ ht₁,
    eq_theta S hA hδ h₂ ht₂, eq_theta S hA hδ h₃ ht₃, eq_theta S hA hδ h₄ ht₄, norm_mul, norm_mul,
    norm_mul]

end FurtherNotions.QuantumSixJ
