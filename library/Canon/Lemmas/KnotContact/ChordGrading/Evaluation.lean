/-
The Maslov index between the tangent planes at the two ends of a chord.
-/
import Canon.Lemmas.KnotContact.ChordGrading.SpherePlanes

/-!
# The Maslov index between the planes at the two ends of a chord

The two planes lie in the complexified tangent plane of the sphere at the direction of the chord,
and each is spanned by multiples of two orthonormal real vectors.  The products of these bases give
the sum of the angles between the planes up to multiples of `π`, and the signs of the factors the
right multiple.

## Main results

* `KnotContact.ChordGrading.eq_of_hasMaslovDegree`: the index is one more than the Morse index of
  the distance at the chord, and the chord is not degenerate.
-/

open Complex Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace KnotContact.ChordGrading

section Trigonometry

variable {z κ z' κ' : ℝ}

/-- The difference of the sums of the angles of `1 + κ (z + i)` and `z + i`, from the signs of
`1 - (z' - z) κ` and `1 + (z' - z) κ'`. -/
theorem angle_bounds (hz : z < z') {a a' b b' : ℝ} {N N' r r' : ℝ} (hN : 0 < N) (hN' : 0 < N')
    (hr : 0 < r) (hr' : 0 < r') (ha : a ∈ Ioo (-Real.pi) Real.pi)
    (ha' : a' ∈ Ioo (-Real.pi) Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hb' : b' ∈ Ioo 0 Real.pi)
    (hbb : b' < b)
    (h1 : N * Real.cos a = 1 + κ * z) (h2 : N * Real.sin a = κ)
    (h1' : N' * Real.cos a' = 1 + κ' * z') (h2' : N' * Real.sin a' = κ')
    (h3 : r * Real.cos b = z) (h4 : r * Real.sin b = 1)
    (h3' : r' * Real.cos b' = z') (h4' : r' * Real.sin b' = 1) :
    ((1 - (z' - z) * κ) * (1 + (z' - z) * κ') < 1 →
      a' + b' - (a + b) ∈ Ioo (-(2 * Real.pi)) 0) ∧
    (0 < 1 - (z' - z) * κ → 0 < 1 + (z' - z) * κ' →
      a' + b' - (a + b) ∈ Ioo (-Real.pi) Real.pi) ∧
    (1 - (z' - z) * κ < 0 → 1 + (z' - z) * κ' < 0 →
      a' + b' - (a + b) ∈ Ioo (-(3 * Real.pi)) (-Real.pi)) := by
  have hπ := Real.pi_pos
  -- the sines of the differences
  have e1 : N * N' * Real.sin (a' - a) = κ' * (1 + κ * z) - κ * (1 + κ' * z') := by
    rw [Real.sin_sub, ← h1, ← h1', ← h2, ← h2']
    ring
  have e2 : N * r' * Real.sin (a - b') = -(1 - (z' - z) * κ) := by
    have : N * r' * Real.sin (a - b') = (N * Real.sin a) * (r' * Real.cos b') -
        (N * Real.cos a) * (r' * Real.sin b') := by rw [Real.sin_sub]; ring
    rw [this, h1, h2, h3', h4']
    ring
  have e3 : N' * r * Real.sin (a' - b) = -(1 + (z' - z) * κ') := by
    have : N' * r * Real.sin (a' - b) = (N' * Real.sin a') * (r * Real.cos b) -
        (N' * Real.cos a') * (r * Real.sin b) := by rw [Real.sin_sub]; ring
    rw [this, h1', h2', h3, h4]
    ring
  have hκ : κ < 0 → a < 0 := fun h => by
    by_contra! h0
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0 ha.2.le
    nlinarith
  have hκp : 0 < κ → 0 < a := fun h => by
    by_contra! h0
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 ha.1.le
    nlinarith
  have hκ' : κ' < 0 → a' < 0 := fun h => by
    by_contra! h0
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0 ha'.2.le
    nlinarith
  refine ⟨fun h => ?_, fun hα hβ => ?_, fun hα hβ => ?_⟩
  · have hs : Real.sin (a' - a) < 0 := by
      have h5 : (z' - z) * (N * N' * Real.sin (a' - a)) < 0 := by
        rw [e1]
        nlinarith
      by_contra! h6
      have := mul_nonneg (sub_pos.2 hz).le (mul_nonneg (mul_pos hN hN').le h6)
      linarith
    have h7 : a' - a < 0 := by
      by_contra! h8
      have h9 : Real.pi < a' - a := by
        by_contra! h9
        exact hs.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h8 h9)
      -- then `κ' > 0 > κ`
      have h10 : 0 < Real.sin a' := Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) ha'.2
      have h11 : Real.sin a < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ha'.2]) ha.1
      have h12 : 0 < κ' := h2' ▸ mul_pos hN' h10
      have h13 : κ < 0 := h2 ▸ mul_neg_of_pos_of_neg hN h11
      nlinarith [mul_pos (sub_pos.2 hz) h12, mul_pos (sub_pos.2 hz) (neg_pos.2 h13)]
    have h14 : -Real.pi < a' - a := by
      by_contra! h15
      have h16 := Real.sin_nonneg_of_nonneg_of_le_pi (x := a' - a + 2 * Real.pi)
        (by linarith [ha.2, ha'.1]) (by linarith)
      rw [Real.sin_add_two_pi] at h16
      linarith
    exact ⟨by linarith [hb.2, hb'.1], by linarith⟩
  · have h5 : Real.sin (a - b') < 0 := by
      by_contra! h6
      have := mul_nonneg (mul_pos hN hr').le h6
      linarith
    have h6 : Real.sin (a' - b) < 0 := by
      by_contra! h6
      have := mul_nonneg (mul_pos hN' hr).le h6
      linarith
    have key {x : ℝ} (h1 : -(2 * Real.pi) < x) (h2 : x < Real.pi) (h3 : Real.sin x < 0) :
        -Real.pi < x ∧ x < 0 := by
      constructor
      · by_contra! h4
        have h5 := Real.sin_nonneg_of_nonneg_of_le_pi (x := x + 2 * Real.pi) (by linarith)
          (by linarith)
        rw [Real.sin_add_two_pi] at h5
        linarith
      · by_contra! h4
        exact h3.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h4 h2.le)
    have h7 := key (by linarith [ha.1, hb'.2]) (by linarith [ha.2, hb'.1]) h5
    have h8 := key (by linarith [ha'.1, hb.2]) (by linarith [ha'.2, hb.1]) h6
    exact ⟨by linarith, by linarith⟩
  · have h5 : 0 < Real.sin (a - b') := by
      by_contra! h6
      have := mul_nonneg (mul_pos hN hr').le (neg_nonneg.2 h6)
      linarith
    have h6 : 0 < Real.sin (a' - b) := by
      by_contra! h6
      have := mul_nonneg (mul_pos hN' hr).le (neg_nonneg.2 h6)
      linarith
    have h7 : 0 < a := hκp (by
      by_contra! h
      nlinarith [mul_nonneg (sub_pos.2 hz).le (neg_nonneg.2 h)])
    have h8 : a' < 0 := hκ' (by
      by_contra! h
      nlinarith [mul_nonneg (sub_pos.2 hz).le h])
    have h9 : 0 < a - b' := by
      by_contra! h10
      exact h5.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h10 (by linarith [hb'.2]))
    have h10 : a' - b < -Real.pi := by
      by_contra! h11
      exact h6.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hb.1]) h11)
    exact ⟨by linarith [ha.2, ha'.1, hb.2, hb'.1], by linarith⟩

/-- The angle of `1 + κ (z + i)` and its length. -/
theorem norm_mul_angle (z κ : ℝ) : 0 < ‖(1 + (z + I) * κ : ℂ)‖ ∧
    arg (1 + (z + I) * κ) ∈ Ioo (-Real.pi) Real.pi ∧
    ‖(1 + (z + I) * κ : ℂ)‖ * Real.cos (arg (1 + (z + I) * κ)) = 1 + κ * z ∧
    ‖(1 + (z + I) * κ : ℂ)‖ * Real.sin (arg (1 + (z + I) * κ)) = κ := by
  have hre : (1 + (z + I) * κ : ℂ).re = 1 + κ * z := by simp [mul_comm]
  have him : (1 + (z + I) * κ : ℂ).im = κ := by simp
  refine ⟨norm_pos_iff.2 fun h => ?_, ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne fun h => ?_⟩, ?_, ?_⟩
  · rw [h] at hre him
    simp only [zero_re, zero_im] at hre him
    rw [← him] at hre
    norm_num at hre
  · obtain ⟨h1, h2⟩ := arg_eq_pi_iff.1 h
    rw [him] at h2
    rw [hre, h2] at h1
    norm_num at h1
  · rw [norm_mul_cos_arg, hre]
  · rw [norm_mul_sin_arg, him]

/-- The sum of the angles of `i (1 + κ (z + i))` and `1 - i z` is `π` times the phase. -/
theorem coeff_mul_eq (z κ : ℝ) : I * (1 + (z + I) * κ) * (1 - z * I) =
    (‖(1 + (z + I) * κ : ℂ)‖ * √(1 + z ^ 2) : ℝ) * exp ((Real.pi * spherePhase κ z : ℝ) * I) := by
  obtain ⟨-, -, h1, h2⟩ := norm_mul_angle z κ
  have h3 : √(1 + z ^ 2) * Real.cos (Real.arctan z) = 1 := by
    rw [Real.cos_arctan]
    field_simp
  have h4 : √(1 + z ^ 2) * Real.sin (Real.arctan z) = z := by
    rw [Real.sin_arctan]
    field_simp
  have h5 : Real.pi * spherePhase κ z =
      Real.pi / 2 + (arg (1 + (z + I) * κ) - Real.arctan z) := by
    rw [spherePhase]
    field_simp
  rw [h5, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two, Real.cos_sub, Real.sin_sub]
  generalize √(1 + z ^ 2) = r at *
  generalize Real.cos (Real.arctan z) = c at *
  generalize Real.sin (Real.arctan z) = s at *
  generalize Real.cos (arg (1 + (z + I) * κ)) = c' at *
  generalize Real.sin (arg (1 + (z + I) * κ)) = s' at *
  generalize ‖(1 + (z + I) * κ : ℂ)‖ = N at *
  refine Complex.ext ?_ ?_
  · simp
    linear_combination r * c * h2 + κ * h3 - r * s * h1 - (1 + κ * z) * h4
  · simp
    linear_combination -(r * c * h1) - (1 + κ * z) * h3 - r * s * h2 - κ * h4

/-- The Maslov index, from the determinant of the imaginary parts and that of the products of two
bases of the planes. -/
theorem index_eq (hz : z < z') {c a₁ a₂ δ : ℝ} {m : ℤ} (hc : c ^ 2 ≤ 1) (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1)
    (ha₂ : a₂ ∈ Ioo (0 : ℝ) 1)
    (h1 : c ^ 2 - (1 - (z' - z) * κ) * (1 + (z' - z) * κ') =
      δ * (Real.sin (Real.pi * a₁) * Real.sin (Real.pi * a₂)))
    (h2 : conj (I * (1 + (z + I) * κ) * (1 - z * I)) * (I * (1 + (z' + I) * κ') * (1 - z' * I)) =
      δ * exp (-(Real.pi * (a₁ + a₂) : ℝ) * I))
    (hm : (m : ℝ) = spherePhase κ z - spherePhase κ' z' + 2 - (a₁ + a₂)) :
    ((1 - (z' - z) * κ) * (1 + (z' - z) * κ') < c ^ 2 ∧ m = 2) ∨
    (c ^ 2 < (1 - (z' - z) * κ) * (1 + (z' - z) * κ') ∧ 0 < 1 - (z' - z) * κ ∧
      0 < 1 + (z' - z) * κ' ∧ m = 1) ∨
    (c ^ 2 < (1 - (z' - z) * κ) * (1 + (z' - z) * κ') ∧ 1 - (z' - z) * κ < 0 ∧
      1 + (z' - z) * κ' < 0 ∧ m = 3) := by
  have hπ := Real.pi_pos
  obtain ⟨hN, ha, e1, e2⟩ := norm_mul_angle z κ
  obtain ⟨hN', ha', e1', e2'⟩ := norm_mul_angle z' κ'
  have hr (z : ℝ) : 0 < √(1 + z ^ 2) := by positivity
  have hb (z : ℝ) : Real.pi / 2 - Real.arctan z ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.arctan_lt_pi_div_two z], by linarith [Real.neg_pi_div_two_lt_arctan z]⟩
  have e3 (z : ℝ) : √(1 + z ^ 2) * Real.cos (Real.pi / 2 - Real.arctan z) = z := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
    field_simp
  have e4 (z : ℝ) : √(1 + z ^ 2) * Real.sin (Real.pi / 2 - Real.arctan z) = 1 := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan]
    field_simp
  have hD := angle_bounds hz hN hN' (hr z) (hr z') ha ha' (hb z) (hb z')
    (by linarith [Real.arctan_strictMono hz]) e1 e2 e1' e2' (e3 z) (e4 z) (e3 z') (e4 z')
  -- the sign of the determinant is the parity of the index
  have hδ : δ = ‖(1 + (z + I) * κ : ℂ)‖ * √(1 + z ^ 2) *
      (‖(1 + (z' + I) * κ' : ℂ)‖ * √(1 + z' ^ 2)) * (-1) ^ m := by
    have h3 : ((2 * Real.pi - m * Real.pi : ℝ) : ℂ) * I = -((Real.pi * spherePhase κ z : ℝ) * I) +
        (Real.pi * spherePhase κ' z' : ℝ) * I - -(Real.pi * (a₁ + a₂) : ℝ) * I := by
      have : (2 * Real.pi - m * Real.pi : ℝ) = -(Real.pi * spherePhase κ z) +
          Real.pi * spherePhase κ' z' + Real.pi * (a₁ + a₂) := by
        rw [hm]
        ring
      rw [this]
      push_cast
      ring
    rw [coeff_mul_eq, coeff_mul_eq, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I,
      mul_mul_mul_comm, ← exp_add, mul_neg] at h2
    have h4 := congrArg Complex.re
      ((mul_div_assoc _ _ _).symm.trans ((div_eq_iff (exp_ne_zero _)).2 h2))
    rw [← exp_sub, ← h3, ← ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_two_pi_sub,
      Real.cos_int_mul_pi, ofReal_re] at h4
    exact h4.symm
  have hs₁ : 0 < Real.sin (Real.pi * a₁) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ha₁.1])
    (by nlinarith [ha₁.2])
  have hs₂ : 0 < Real.sin (Real.pi * a₂) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ha₂.1])
    (by nlinarith [ha₂.2])
  have hpos : 0 < ‖(1 + (z + I) * κ : ℂ)‖ * √(1 + z ^ 2) *
      (‖(1 + (z' + I) * κ' : ℂ)‖ * √(1 + z' ^ 2)) * (Real.sin (Real.pi * a₁) *
        Real.sin (Real.pi * a₂)) := by
    have := hr z
    have := hr z'
    positivity
  have hm' : m * Real.pi = -(arg (1 + (z' + I) * κ') + (Real.pi / 2 - Real.arctan z') -
      (arg (1 + (z + I) * κ) + (Real.pi / 2 - Real.arctan z))) + 2 * Real.pi -
        Real.pi * (a₁ + a₂) := by
    rw [hm, spherePhase, spherePhase]
    field_simp
    ring
  obtain ⟨hD1, hD2, hD3⟩ := hD
  have hA : 0 < Real.pi * (a₁ + a₂) := mul_pos hπ (add_pos ha₁.1 ha₂.1)
  have hA' : Real.pi * (a₁ + a₂) < 2 * Real.pi := by nlinarith [ha₁.2, ha₂.2]
  have key {x y : ℝ} (h : x * Real.pi < y * Real.pi) : x < y := lt_of_mul_lt_mul_right h hπ.le
  rcases m.even_or_odd with he | ho
  · left
    rw [he.neg_one_zpow, mul_one] at hδ
    have h3 : (1 - (z' - z) * κ) * (1 + (z' - z) * κ') < c ^ 2 := by
      rw [← hδ, ← h1] at hpos
      linarith
    obtain ⟨h4, h5⟩ := hD1 (h3.trans_le hc)
    have h6 : (0 : ℝ) < m := key (by linarith)
    have h7 : (m : ℝ) < 4 := key (by linarith)
    have h8 : 0 < m := by exact_mod_cast h6
    have h9 : m < 4 := by exact_mod_cast h7
    obtain ⟨k, rfl⟩ := he
    exact ⟨h3, by omega⟩
  · right
    rw [ho.neg_one_zpow, mul_neg_one] at hδ
    have h3 : c ^ 2 < (1 - (z' - z) * κ) * (1 + (z' - z) * κ') := by
      rw [← neg_eq_iff_eq_neg] at hδ
      rw [← hδ, neg_mul, ← h1] at hpos
      linarith
    have h4 := (sq_nonneg c).trans_lt h3
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · left
      obtain ⟨h7, h8⟩ := hD2 h5 h6
      have h9 : (-1 : ℝ) < m := key (by linarith)
      have h10 : (m : ℝ) < 3 := key (by linarith)
      have h11 : -1 < m := by exact_mod_cast h9
      have h12 : m < 3 := by exact_mod_cast h10
      obtain ⟨k, rfl⟩ := ho
      exact ⟨h3, h5, h6, by omega⟩
    · right
      obtain ⟨h7, h8⟩ := hD3 h5 h6
      have h9 : (1 : ℝ) < m := key (by linarith)
      have h10 : (m : ℝ) < 5 := key (by linarith)
      have h11 : 1 < m := by exact_mod_cast h9
      have h12 : m < 5 := by exact_mod_cast h10
      obtain ⟨k, rfl⟩ := ho
      exact ⟨h3, h5, h6, by omega⟩

end Trigonometry

section Planes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem card_eq_two {d : ℕ} {e : Fin d → E} (he : Orthonormal ℂ e) {u : Fin 2 → E}
    (hu : ∀ i, u i ≠ 0) (hu' : ⟪u 0, u 1⟫_ℂ = 0)
    (h : Submodule.span ℝ (range u) = Submodule.span ℝ (range e)) : d = 2 := by
  have h1 : LinearIndependent ℂ u :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hu fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hu' | exact inner_eq_zero_symm.1 hu'
  have h0 := smul_left_injective ℝ (one_ne_zero (α := ℂ))
  have h2 := finrank_span_eq_card (h1.restrict_scalars (R := ℝ) h0)
  have h3 := finrank_span_eq_card (he.linearIndependent.restrict_scalars (R := ℝ) h0)
  rw [h, h3] at h2
  simpa using h2

theorem inner_combination {e : Fin 2 → E} (he : Orthonormal ℂ e) (x y : Fin 2 → ℝ)
    (w : Fin 2 → ℂ) :
    ⟪∑ i, x i • w i • e i, ∑ i, y i • e i⟫_ℂ = ∑ i, x i * y i * conj (w i) := by
  have h (r : ℝ) (v : E) : r • v = (r : ℂ) • v := rfl
  have h0 := orthonormal_iff_ite.1 he
  simp only [Fin.sum_univ_two, h, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, h0]
  simp
  ring

/-- The products of two bases of two planes, one of which is turned against the other. -/
theorem exists_determinant {e : Fin 2 → E} (he : Orthonormal ℂ e) {a : Fin 2 → ℝ} {u v : Fin 2 → E}
    (hu : Submodule.span ℝ (range u) = Submodule.span ℝ (range e))
    (hv : Submodule.span ℝ (range v) =
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * a j) : ℂ) • e j)) :
    ∃ δ : ℝ, ⟪v 0, u 0⟫_ℂ * ⟪v 1, u 1⟫_ℂ - ⟪v 1, u 0⟫_ℂ * ⟪v 0, u 1⟫_ℂ =
        δ * exp (-(Real.pi * (a 0 + a 1) : ℝ) * I) ∧
      (⟪v 0, u 0⟫_ℂ).im * (⟪v 1, u 1⟫_ℂ).im - (⟪v 1, u 0⟫_ℂ).im * (⟪v 0, u 1⟫_ℂ).im =
        δ * (Real.sin (Real.pi * a 0) * Real.sin (Real.pi * a 1)) := by
  have h1 (i : Fin 2) := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hu ▸ Submodule.subset_span (mem_range_self i))
  have h2 (i : Fin 2) := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hv ▸ Submodule.subset_span (mem_range_self i))
  choose x hx using h1
  choose y hy using h2
  have h3 (i j : Fin 2) : ⟪v i, u j⟫_ℂ = y i 0 * x j 0 * exp (-(Real.pi * a 0 : ℝ) * I) +
      y i 1 * x j 1 * exp (-(Real.pi * a 1 : ℝ) * I) := by
    rw [← hx, ← hy, inner_combination he, Fin.sum_univ_two]
    simp only [Circle.coe_exp, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul]
  refine ⟨(y 0 0 * y 1 1 - y 0 1 * y 1 0) * (x 0 0 * x 1 1 - x 0 1 * x 1 0), ?_, ?_⟩
  · have h4 : exp (-(Real.pi * (a 0 + a 1) : ℝ) * I) =
        exp (-(Real.pi * a 0 : ℝ) * I) * exp (-(Real.pi * a 1 : ℝ) * I) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    simp only [h3, h4]
    push_cast
    ring
  · have h4 (i j : Fin 2) : (⟪v i, u j⟫_ℂ).im = -(y i 0 * x j 0 * Real.sin (Real.pi * a 0) +
        y i 1 * x j 1 * Real.sin (Real.pi * a 1)) := by
      rw [h3, ← ofReal_neg, ← ofReal_neg, ← ofReal_mul, ← ofReal_mul, add_im, im_ofReal_mul,
        im_ofReal_mul, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_neg]
      ring
    simp only [h4]
    ring

end Planes

/-- The inner products between the bases of two tangent planes of the sphere at one point. -/
theorem inner_tangents {p T T' : Space} (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫_ℝ = 0)
    (hT' : ‖T'‖ = 1) (hpT' : ⟪p, T'⟫_ℝ = 0) :
    ⟪cross T p, cross T' p⟫_ℝ = ⟪T, T'⟫_ℝ ∧ ⟪cross T p, T'⟫_ℝ = -⟪T, cross T' p⟫_ℝ ∧
      ⟪T, T'⟫_ℝ ^ 2 + ⟪T, cross T' p⟫_ℝ ^ 2 = 1 := by
  have h (v : Space) : cross v p = -cross p v := by
    ext i
    fin_cases i <;> simp [cross, crossProduct, mul_comm]
  have h1 := inner_cross_sq p T T'
  simp only [real_inner_self_eq_norm_sq, hp, hT, hT', hpT', real_inner_comm p T, hpT] at h1
  rw [h, h, inner_neg_neg, inner_cross_cross, inner_neg_left, inner_neg_right, inner_cross_swap,
    real_inner_self_eq_norm_sq, hp, hpT']
  refine ⟨by ring, rfl, by linarith⟩

/-- **The index between the planes at the two ends of a chord.** -/
theorem eq_of_hasMaslovDegree {p T T' : Space} (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (hpT : ⟪p, T⟫_ℝ = 0)
    (hT' : ‖T'‖ = 1) (hpT' : ⟪p, T'⟫_ℝ = 0) {κ κ' z l : ℝ} (hl : 0 < l)
    {Y : Set (EuclideanSpace ℂ (Fin 3))} {y : EuclideanSpace ℂ (Fin 3)} {k : ℤ}
    (h : EmbeddedKahler.HasMaslovDegree Y y (spherePlane p T' κ' (z + l)) (spherePhase κ' (z + l))
      (spherePlane p T κ z) (spherePhase κ z) (k + 1)) :
    (1 - l * κ) * (1 + l * κ') - ⟪T, T'⟫_ℝ ^ 2 ≠ 0 ∧
      k = if (1 - l * κ) * (1 + l * κ') < ⟪T, T'⟫_ℝ ^ 2 then 1
        else if 1 - l * κ < 0 then 2 else 0 := by
  obtain ⟨d, e, a, he, -, ha, h0, h1, hk⟩ := h
  obtain ⟨e1, e2, e3⟩ := inner_tangents hp hT hpT hT' hpT'
  obtain ⟨e4, -, e5⟩ := inner_tangents hp hT' hpT' hT' hpT'
  have h4 : ‖cross T' p‖ = 1 := by
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT',
      sq_eq_sq₀ (norm_nonneg _) zero_le_one] at e4
  rw [real_inner_self_eq_norm_sq, hT', one_pow, one_pow, add_eq_left, sq_eq_zero_iff] at e5
  obtain rfl : d = 2 := by
    refine card_eq_two he (u := sphereFrame p T' κ' (z + l)) ?_ ?_ h0
    · have h5 : (-κ' + (1 + (z + l : ℝ) * κ') * I : ℂ) ≠ 0 := fun h => by
        have h6 := congrArg Complex.re h
        have h7 := congrArg Complex.im h
        simp at h6 h7
        simp [h6] at h7
      have h6 : (1 - (z + l : ℝ) * I : ℂ) ≠ 0 := fun h => by
        have h6 := congrArg Complex.re h
        simp at h6
      rw [Fin.forall_fin_two]
      exact ⟨smul_ne_zero h5 (realVector_ne_zero hT'), smul_ne_zero h6 (realVector_ne_zero h4)⟩
    · simp only [sphereFrame, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left,
        inner_smul_right, inner_realVector, e5, ofReal_zero, mul_zero]
  obtain ⟨δ, h2, h3⟩ := exists_determinant he h0 h1
  simp only [sphereFrame, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left,
    inner_smul_right, inner_realVector, e1, e2] at h2 h3
  have hc : (⟪T, T'⟫_ℝ : ℂ) ^ 2 + (⟪T, cross T' p⟫_ℝ : ℂ) ^ 2 = 1 := by exact_mod_cast e3
  generalize ⟪T, T'⟫_ℝ = c at *
  generalize ⟪T, cross T' p⟫_ℝ = s at *
  have h5 := index_eq (z := z) (z' := z + l) (κ := κ) (κ' := κ') (c := c) (δ := δ) (m := k + 1)
    (by linarith) (by nlinarith) (ha 0) (ha 1) ?_ ?_ ?_
  · simp only [add_sub_cancel_left] at h5
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6, h7, h8⟩ | ⟨h5, h6, h7, h8⟩
    · exact ⟨by linarith, by rw [if_pos h5]; omega⟩
    · exact ⟨by linarith, by rw [if_neg h5.not_gt, if_neg h6.not_gt]; omega⟩
    · exact ⟨by linarith, by rw [if_neg h5.not_gt, if_pos h6]; omega⟩
  · rw [← h3]
    simp
    linear_combination ((1 - l * κ) * (1 + l * κ')) * e3
  · have h6 (z κ : ℝ) : I * (1 + (z + I) * κ) = -κ + (1 + z * κ) * I := by
      linear_combination κ * I_sq
    rw [← h2, h6, h6, map_mul, ofReal_neg]
    linear_combination (-(conj (-κ + (1 + z * κ) * I : ℂ) * conj (1 - z * I : ℂ) *
      ((-κ' + (1 + (z + l : ℝ) * κ') * I) * (1 - (z + l : ℝ) * I)))) * hc
  · rw [Fin.sum_univ_two] at hk
    rw [hk]
    push_cast
    ring

end KnotContact.ChordGrading

end
