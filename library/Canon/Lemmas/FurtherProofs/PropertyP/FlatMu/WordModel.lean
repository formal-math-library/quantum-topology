/-
The derivatives of the combination of words at its two zeros.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.WordZero

/-!
# The derivatives at the two zeros of the words

## Main results

* `FurtherProofs.PropertyP.norm_wordDeriv_sub_le`: the derivatives differ by a rotation.
* `FurtherProofs.PropertyP.norm_le_norm_wordDeriv`: the derivatives are injective.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {T J u v P Q : ℍ[ℝ]} {ε : ℝ}

section Exchange

variable (hT : T * T = -1) (hTn : ‖T‖ = 1) (hJ : J * J = -1) (hJn : ‖J‖ = 1)
  (hTJ : T * J = -(J * T)) (hP : ‖T * P - P * T‖ ≤ ε) (hQ : ‖T * Q - Q * T‖ ≤ ε)
include hT hTn hJn hTJ hP hQ

include hJ in
/-- The two lines are exchanged. -/
theorem norm_exchange_sub_le : ‖(Q - P * J) - T * (P - Q * J) * (T * J)‖ ≤ 2 * ε := by
  have h1 : J * (T * J) = T := by
    rw [hTJ, mul_neg, ← mul_assoc, hJ, neg_one_mul, neg_neg]
  have h2 : ∀ X : ℍ[ℝ], T * X * T = (T * X - X * T) * T - X := fun X => by
    rw [sub_mul, mul_assoc X, hT, mul_neg_one]
    abel
  have h3 : (Q - P * J) - T * (P - Q * J) * (T * J) =
      (T * Q - Q * T) * T - (T * P - P * T) * (T * J) := by
    have h4 : T * (P - Q * J) * (T * J) = T * P * T * J - T * Q * T := by
      rw [mul_sub, sub_mul, mul_assoc T (Q * J), mul_assoc Q, h1]
      simp only [mul_assoc]
    rw [h4, h2, h2, sub_mul _ P J, mul_assoc]
    abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hTn, hJn, mul_one, mul_one, mul_one]
  linarith

/-- The parts of a combination. -/
theorem norm_le_norm_sub_mul_add : ‖P‖ ≤ ‖P - Q * J‖ + ε ∧ ‖Q‖ ≤ ‖P - Q * J‖ + ε := by
  have h2 : ∀ X : ℍ[ℝ], T * X * T = (T * X - X * T) * T - X := fun X => by
    rw [sub_mul, mul_assoc X, hT, mul_neg_one]
    abel
  have h3 : T * (P - Q * J) * T =
      (T * P - P * T) * T - P + ((T * Q - Q * T) * (T * J) - Q * J) := by
    have h4 : T * (Q * J) * T = -(T * Q * T * J) := by
      have h5 : J * T = -(T * J) := by rw [hTJ, neg_neg]
      rw [← mul_assoc T Q J, mul_assoc _ J T, h5, mul_neg]
      simp only [mul_assoc]
    rw [mul_sub, sub_mul, h2, h4, h2, sub_neg_eq_add, sub_mul _ Q J, mul_assoc]
  have h5 : ‖T * (P - Q * J) * T‖ = ‖P - Q * J‖ := by rw [norm_mul, norm_mul, hTn, one_mul, mul_one]
  have h6 : (2 : ℝ) • P = (P - Q * J) - T * (P - Q * J) * T +
      ((T * P - P * T) * T + (T * Q - Q * T) * (T * J)) := by
    rw [h3, two_smul]
    abel
  have h7 : (2 : ℝ) • (Q * J) = -((P - Q * J) + T * (P - Q * J) * T) +
      ((T * P - P * T) * T + (T * Q - Q * T) * (T * J)) := by
    rw [h3, two_smul]
    abel
  have h8 : ‖(T * P - P * T) * T + (T * Q - Q * T) * (T * J)‖ ≤ 2 * ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hTn, hJn, mul_one, mul_one, mul_one]
    linarith
  have h9 : ∀ X : ℍ[ℝ], ‖(2 : ℝ) • X‖ = 2 * ‖X‖ := fun X => by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  constructor
  · have h10 := congrArg norm h6
    rw [h9] at h10
    linarith [(norm_add_le ((P - Q * J) - T * (P - Q * J) * T)
      ((T * P - P * T) * T + (T * Q - Q * T) * (T * J))),
      norm_sub_le (P - Q * J) (T * (P - Q * J) * T)]
  · have h10 := congrArg norm h7
    rw [h9, norm_mul, hJn, mul_one] at h10
    linarith [(norm_add_le (-((P - Q * J) + T * (P - Q * J) * T))
      ((T * P - P * T) * T + (T * Q - Q * T) * (T * J))),
      norm_neg ((P - Q * J) + T * (P - Q * J) * T), norm_add_le (P - Q * J) (T * (P - Q * J) * T)]

end Exchange

theorem norm_mul_sub_mul_half_le (h : ‖T * u - u * T‖ ≤ 2 * ε) (x : ℝ) :
    ‖T * ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u) - ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u) * T‖ ≤ ε := by
  have h1 : T * ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u) - ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u) * T =
      -((1 / 2 : ℝ) • (T * u - u * T)) := by
    rw [mul_sub, sub_mul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, mul_smul_comm,
      smul_mul_assoc, smul_sub]
    abel
  rw [h1, norm_neg, norm_smul]
  norm_num
  linarith

theorem abs_le_norm_sub {x : ℝ} (hu : u.re = 0) : |x| ≤ ‖(x : ℍ[ℝ]) - (1 / 2 : ℝ) • u‖ ∧
    ‖u‖ ≤ 2 * ‖(x : ℍ[ℝ]) - (1 / 2 : ℝ) • u‖ := by
  constructor
  · simpa [hu] using abs_re_le_norm ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u)
  · have h1 := norm_im_le ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u)
    have h2 : ((x : ℍ[ℝ]) - (1 / 2 : ℝ) • u).im = -((1 / 2 : ℝ) • u) := by
      ext <;> simp [hu]
    rw [h2, norm_neg, norm_smul] at h1
    norm_num at h1 ⊢
    linarith

section Word

variable (hT : T * T = -1) (hTn : ‖T‖ = 1) (hJ : J * J = -1) (hJn : ‖J‖ = 1)
  (hTJ : T * J = -(J * T)) (hu : ‖T * u - u * T‖ ≤ 2 * ε) (hv : ‖T * v - v * T‖ ≤ 2 * ε)
include hT hTn hJn hTJ hu hv

include hJ in
/-- **The derivatives at the two zeros** differ by a rotation, up to `ε`. -/
theorem norm_wordDeriv_sub_le (n : Fin 2) (ζ : ℂ) :
    ‖wordDeriv J (n + 1) u v ζ - T * wordDeriv J n u v ζ * (T * J)‖ ≤ 2 * ε := by
  have h1 := norm_mul_sub_mul_half_le hu (20 * ζ.re)
  have h2 := norm_mul_sub_mul_half_le hv (20 * ζ.im)
  fin_cases n
  exacts [norm_exchange_sub_le hT hTn hJ hJn hTJ h1 h2,
    norm_exchange_sub_le hT hTn hJ hJn hTJ h2 h1]

/-- **The derivative at a zero is injective**, up to `ε`. -/
theorem norm_le_norm_wordDeriv (hu0 : u.re = 0) (hv0 : v.re = 0) (n : Fin 2) (ζ : ℂ) :
    ‖u‖ ≤ 2 * (‖wordDeriv J n u v ζ‖ + ε) ∧ ‖v‖ ≤ 2 * (‖wordDeriv J n u v ζ‖ + ε) ∧
      ‖ζ‖ ≤ ‖wordDeriv J n u v ζ‖ + ε := by
  have h1 := norm_mul_sub_mul_half_le hu (20 * ζ.re)
  have h2 := norm_mul_sub_mul_half_le hv (20 * ζ.im)
  have key : ∀ {x : ℝ}, ‖((20 * ζ.re : ℝ) : ℍ[ℝ]) - (1 / 2 : ℝ) • u‖ ≤ x →
      ‖((20 * ζ.im : ℝ) : ℍ[ℝ]) - (1 / 2 : ℝ) • v‖ ≤ x → ‖u‖ ≤ 2 * x ∧ ‖v‖ ≤ 2 * x ∧ ‖ζ‖ ≤ x :=
    fun {x} hx hx' => by
      obtain ⟨h3, h4⟩ := abs_le_norm_sub (x := 20 * ζ.re) hu0
      obtain ⟨h5, h6⟩ := abs_le_norm_sub (x := 20 * ζ.im) hv0
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h3 h5
      exact ⟨by linarith, by linarith, (Complex.norm_le_abs_re_add_abs_im ζ).trans
        (by linarith [abs_nonneg ζ.re, abs_nonneg ζ.im])⟩
  fin_cases n
  · obtain ⟨h3, h4⟩ := norm_le_norm_sub_mul_add hT hTn hJn hTJ h1 h2
    exact key h3 h4
  · obtain ⟨h3, h4⟩ := norm_le_norm_sub_mul_add hT hTn hJn hTJ h2 h1
    exact key h4 h3

end Word

end FurtherProofs.PropertyP
