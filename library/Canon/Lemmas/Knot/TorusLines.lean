/-
Closed straight lines on the tori `|z₁| = r₁`, `|z₂| = r₂` of `ℝ⁴ = ℂ²`.
-/
import Canon.Lemmas.Knot.TorusPoint
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Straight lines on a torus

In the angle coordinates `(θ, ψ) ↦ (r₁ e^{iθ}, r₂ e^{iψ})` of a torus in `ℝ⁴ = ℂ²`, a line with
integer direction `(a, b)` closes up.  This file has the facts that make a family of parallel
such lines a link: period, velocity, and the arithmetic that separates the lines and makes each of
them simple.  Everything is stated for plain real functions.
-/

open Real

namespace Knot

/-- The arithmetic of parallel closed lines on a torus.  Take a coprime integer direction
`(a, b)`, a number `d` of lines, and a step `(u, v)` between consecutive lines on which the linear
form `b x - a y` takes the value `2π c / d` with `c` coprime to `d`.  If the points at parameters
`s` on the `j`-th line and `t` on the `k`-th line (with `j, k < d` and `D = s - t`) agree modulo
`2π` in both angles, then `j = k` and `D` is an integer multiple of `2π`. -/
theorem torusLines_injective {a b c : ℤ} (hab : IsCoprime a b) {d j k : ℕ}
    (hcd : IsCoprime c (d : ℤ)) (hj : j < d) (hk : k < d) {u v D : ℝ}
    (huv : (b : ℝ) * u - a * v = 2 * π * c / d)
    (h₁ : ∃ m : ℤ, (a : ℝ) * D + ((j : ℝ) - k) * u = m * (2 * π))
    (h₂ : ∃ n : ℤ, (b : ℝ) * D + ((j : ℝ) - k) * v = n * (2 * π)) :
    j = k ∧ ∃ i : ℤ, D = i * (2 * π) := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hj
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  -- the linear form `b x - a y` kills the direction and measures the distance between the lines
  have key : (((j : ℤ) - k) * c : ℤ) = (b * m - a * n) * (d : ℤ) := by
    have e1 : ((j : ℝ) - k) * ((b : ℝ) * u - a * v) = ((b : ℝ) * m - a * n) * (2 * π) := by
      linear_combination (b : ℝ) * hm - (a : ℝ) * hn
    rw [huv] at e1
    have e3 : (2 * π * c / d) * (d : ℝ) = 2 * π * c := div_mul_cancel₀ _ hdR
    have e : (((j : ℝ) - k) * c) * (2 * π) = ((b : ℝ) * m - a * n) * d * (2 * π) := by
      calc ((j : ℝ) - k) * c * (2 * π) = ((j : ℝ) - k) * ((2 * π * c / d) * d) := by
            rw [e3]; ring
        _ = (((j : ℝ) - k) * (2 * π * c / d)) * d := by ring
        _ = (((b : ℝ) * m - a * n) * (2 * π)) * d := by rw [e1]
        _ = ((b : ℝ) * m - a * n) * d * (2 * π) := by ring
    have e' := mul_right_cancel₀ h2pi e
    exact_mod_cast e'
  have hdvd : (d : ℤ) ∣ (j : ℤ) - k := by
    have h1 : (d : ℤ) ∣ ((j : ℤ) - k) * c := ⟨b * m - a * n, by rw [key]; ring⟩
    exact hcd.symm.dvd_of_dvd_mul_right h1
  have hjk : j = k := by
    obtain ⟨e, he⟩ := hdvd
    have hjd : (j : ℤ) < d := by exact_mod_cast hj
    have hkd : (k : ℤ) < d := by exact_mod_cast hk
    have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have he0 : e = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : e ≤ -1 := Int.le_of_lt_add_one (h.trans_le (by norm_num))
        nlinarith
      · have : 1 ≤ e := Int.le_of_lt_add_one (lt_add_of_pos_left _ h)
        nlinarith
    rw [he0, mul_zero] at he
    omega
  refine ⟨hjk, ?_⟩
  subst hjk
  simp only [sub_self, zero_mul, add_zero] at hm hn
  exact exists_int_mul_two_pi_of_isCoprime hab ⟨m, hm⟩ ⟨n, hn⟩

/-- For integers `p`, `q` that are not both zero, the quotients of `q` and `p` by their greatest
common divisor are coprime. -/
theorem isCoprime_div_gcd {p q : ℤ} (h : 0 < Int.gcd p q) :
    IsCoprime (q / (Int.gcd p q : ℤ)) (p / (Int.gcd p q : ℤ)) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
  exact Int.gcd_div_gcd_div_gcd h

/-- For integers `p`, `q` that are not both zero, the step `2π (p, -q) / (p² + q²)` is at distance
`2π / gcd(p, q)` from the line of direction `(q, p) / gcd(p, q)` through the origin, when the
distance is measured by the linear form `(x, y) ↦ (p / gcd) x - (q / gcd) y`. -/
theorem div_gcd_mul_step {p q : ℤ} (h : 0 < Int.gcd p q) :
    ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * (2 * π * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2))
      - ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * (-(2 * π * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)))
      = 2 * π * (1 : ℤ) / (Int.gcd p q : ℕ) := by
  set d : ℕ := Int.gcd p q with hd
  obtain ⟨P, hP⟩ : (d : ℤ) ∣ p := Int.gcd_dvd_left p q
  obtain ⟨Q, hQ⟩ : (d : ℤ) ∣ q := Int.gcd_dvd_right p q
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast h.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hPd : p / (d : ℤ) = P := by rw [hP]; exact Int.mul_ediv_cancel_left _ hd0
  have hQd : q / (d : ℤ) = Q := by rw [hQ]; exact Int.mul_ediv_cancel_left _ hd0
  have hpr : (p : ℝ) = d * P := by exact_mod_cast hP
  have hqr : (q : ℝ) = d * Q := by exact_mod_cast hQ
  have hPQ : (P : ℝ) ^ 2 + (Q : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hP0 : (P : ℝ) = 0 := by nlinarith [sq_nonneg (P : ℝ), sq_nonneg (Q : ℝ)]
    have hQ0 : (Q : ℝ) = 0 := by nlinarith [sq_nonneg (P : ℝ), sq_nonneg (Q : ℝ)]
    have hP0' : P = 0 := by exact_mod_cast hP0
    have hQ0' : Q = 0 := by exact_mod_cast hQ0
    have hp0 : p = 0 := by rw [hP, hP0', mul_zero]
    have hq0 : q = 0 := by rw [hQ, hQ0', mul_zero]
    rw [hp0, hq0] at hd
    simp at hd
    exact h.not_ge hd.le
  rw [hPd, hQd, hpr, hqr]
  have hN : ((d : ℝ) * P) ^ 2 + ((d : ℝ) * Q) ^ 2 ≠ 0 := by
    have : ((d : ℝ) * P) ^ 2 + ((d : ℝ) * Q) ^ 2 = (d : ℝ) ^ 2 * ((P : ℝ) ^ 2 + (Q : ℝ) ^ 2) := by
      ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 hdR) hPQ
  push_cast
  field_simp
  ring

namespace torusPoint

/-- A curve of polar points whose angles are affine functions of the parameter with integer
slopes has period `2π`. -/
theorem periodic_affine (r₁ r₂ : ℝ) (a b : ℤ) (α β : ℝ) :
    Function.Periodic (fun t : ℝ => torusPoint r₁ r₂ (a * t + α) (b * t + β)) (2 * π) := by
  intro t
  show torusPoint r₁ r₂ (a * (t + 2 * π) + α) (b * (t + 2 * π) + β)
    = torusPoint r₁ r₂ (a * t + α) (b * t + β)
  rw [← add_int_mul_two_pi r₁ r₂ (a * t + α) (b * t + β) a b]
  congr 1 <;> ring

/-- A curve of polar points with non-zero radii whose angles are affine functions of the
parameter, not both constant, has nowhere vanishing velocity. -/
theorem deriv_affine_ne_zero {r₁ r₂ : ℝ} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (α β t : ℝ) :
    deriv (fun t : ℝ => torusPoint r₁ r₂ (a * t + α) (b * t + β)) t ≠ 0 := by
  have hf : HasDerivAt (fun s : ℝ => a * s + α) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const α
  have hg : HasDerivAt (fun s : ℝ => b * s + β) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).add_const β
  refine deriv_ne_zero hf hg ?_
  rcases hab with h | h
  · exact Or.inl (mul_ne_zero h₁ h)
  · exact Or.inr (mul_ne_zero h₂ h)

end torusPoint

end Knot
