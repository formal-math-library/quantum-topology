import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The eight exceptional values of the HOMFLY-PT evaluation

The eight complex numbers `±1`, `±i`, `±e ^ (2 π i / 3)`, `±e ^ (4 π i / 3)` are exactly the
complex numbers `t` with `t ^ k = 1` for some `k ∈ {2, 3, 4, 6}`.
-/

namespace LinkPoly

/-- The number `ζ = e ^ (2 π i / 3)` is a cube root of unity. -/
private theorem exp_two_pi_div_three_pow :
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- The number `ζ = e ^ (2 π i / 3)` is not `1`. -/
private theorem exp_two_pi_div_three_ne_one :
    Complex.exp (2 * Real.pi * Complex.I / 3) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : (1 : ℂ) = 3 * n := by
    have : (2 * Real.pi * Complex.I : ℂ) * 1 = (2 * Real.pi * Complex.I) * (3 * n) := by
      linear_combination 3 * hn
    exact mul_left_cancel₀ hpi this
  have h4 : (1 : ℤ) = 3 * n := by exact_mod_cast h3
  omega

/-- The number `ζ = e ^ (2 π i / 3)` satisfies `ζ ^ 2 + ζ + 1 = 0`. -/
private theorem exp_two_pi_div_three_sq_add :
    Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 + Complex.exp (2 * Real.pi * Complex.I / 3) + 1
      = 0 := by
  have h := exp_two_pi_div_three_pow
  have h1 := sub_ne_zero.mpr exp_two_pi_div_three_ne_one
  apply mul_left_cancel₀ h1
  linear_combination h

/-- The number `e ^ (4 π i / 3)` is the square of `ζ = e ^ (2 π i / 3)`. -/
private theorem exp_four_pi_div_three :
    Complex.exp (4 * Real.pi * Complex.I / 3) = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

/-- A complex number `t` is one of the eight numbers `±1`, `±i`, `±e ^ (2 π i / 3)`,
`±e ^ (4 π i / 3)` exactly when `t ^ k = 1` for some `k ∈ {2, 3, 4, 6}`. -/
theorem mem_eightValues_iff (t : ℂ) :
    t ∈ ({1, -1, Complex.I, -Complex.I, Complex.exp (2 * Real.pi * Complex.I / 3),
      -Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (4 * Real.pi * Complex.I / 3),
      -Complex.exp (4 * Real.pi * Complex.I / 3)} : Set ℂ) ↔
    ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), t ^ k = 1 := by
  rw [exp_four_pi_div_three]
  have hζ3 := exp_two_pi_div_three_pow
  have hζ := exp_two_pi_div_three_sq_add
  generalize Complex.exp (2 * Real.pi * Complex.I / 3) = ζ at hζ3 hζ
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  -- the cube roots of unity
  have cube : ∀ u : ℂ, u ^ 3 = 1 → u = 1 ∨ u = ζ ∨ u = ζ ^ 2 := by
    intro u hu
    have h : (u - 1) * ((u - ζ) * (u - ζ ^ 2)) = 0 := by
      linear_combination hu - (u - 1) * u * hζ + (u - 1) * hζ3
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · left; simp
    · left; simp
    · right; right; left; linear_combination (Complex.I ^ 2 - 1) * hI
    · right; right; left; linear_combination (Complex.I ^ 2 - 1) * hI
    · right; left; exact hζ3
    · right; right; right; linear_combination (ζ ^ 3 + 1) * hζ3
    · right; left; linear_combination (ζ ^ 3 + 1) * hζ3
    · right; right; right; linear_combination (ζ ^ 9 + ζ ^ 6 + ζ ^ 3 + 1) * hζ3
  · rintro (h | h | h | h)
    · have h' : (t - 1) * (t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl (sub_eq_zero.mp h')
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h'))
    · rcases cube t h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · have h' : (t - 1) * ((t + 1) * ((t - Complex.I) * (t + Complex.I))) = 0 := by
        linear_combination h - (t ^ 2 - 1) * hI
      rcases mul_eq_zero.mp h' with h' | h'
      · exact Or.inl (sub_eq_zero.mp h')
      · rcases mul_eq_zero.mp h' with h' | h'
        · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h'))
        · rcases mul_eq_zero.mp h' with h' | h'
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h')))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h'))))
    · have h' : (t ^ 3 - 1) * ((-t) ^ 3 - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h' | h'
      · rcases cube t (sub_eq_zero.mp h') with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · rcases cube (-t) (sub_eq_zero.mp h') with h | h | h
        · exact Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (neg_eq_iff_eq_neg.mp h)))))))

end LinkPoly
