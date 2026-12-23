/-
The winding number of a loop in the punctured plane is constant along an annulus.
-/
import Canon.Lemmas.Topology.PuncturedPlaneLoop

/-!
# Winding numbers along an annulus

A continuous map of an annulus into the punctured plane, written as a family of `2π`-periodic
loops `t ↦ H (s, t)`, cannot join a loop that winds `m` times around the origin to a loop that
winds `n ≠ m` times.  The proof lifts the family through the covering map `Complex.exp`.

This is the obstruction used to show that two knots in a manifold that maps to the punctured
plane, such as the core of a solid torus and its reverse, are not concordant.

## Main results

* `Complex.eq_of_annulus_winding`: if `H (0, t) = a * exp (i m t)` and `H (1, t) = b * exp (i n t)`
  for a continuous nowhere vanishing family `H` of `2π`-periodic loops, then `m = n`.
* `Complex.not_exists_annulus_circle_reverse`: the circle `t ↦ exp (i t)` is not joined to the
  reversed circle `t ↦ exp (-i t)` by such a family.
-/

open scoped Real

namespace Complex

/-- If a continuous family `t ↦ H (s, t)` of `2π`-periodic loops in the punctured plane is the loop
`t ↦ a * exp (i m t)` at `s = 0` and the loop `t ↦ b * exp (i n t)` at `s = 1`, then `m = n`: the
winding number around the origin does not change along the family. -/
theorem eq_of_annulus_winding (m n : ℤ) (a b : ℂ) (H : ℝ × ℝ → ℂ) (hH : Continuous H)
    (hne : ∀ p, H p ≠ 0) (hper : ∀ s t, H (s, t + 2 * π) = H (s, t))
    (hstart : ∀ t : ℝ, H (0, t) = a * Complex.exp (m * t * Complex.I))
    (hend : ∀ t : ℝ, H (1, t) = b * Complex.exp (n * t * Complex.I)) : m = n := by
  -- lift `H` through `exp`
  have hbase : Complex.exp (Complex.log (H (0, 0))) = (⟨H, hH⟩ : C(ℝ × ℝ, ℂ)) (0, 0) :=
    Complex.exp_log (hne _)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨H, hH⟩ : C(ℝ × ℝ, ℂ))
      (a₀ := ((0 : ℝ), (0 : ℝ))) (e₀ := Complex.log (H (0, 0))) hbase
      (fun a => by simpa using hne a)
  have hF' : ∀ p, Complex.exp (F p) = H p := fun p => congrFun hF p
  -- the increment of the lift along each loop is an integer multiple of `2 π i`, hence constant
  have hD : Continuous fun s : ℝ => F (s, 2 * π) - F (s, 0) := by fun_prop
  have hDint : ∀ s : ℝ, ∃ k : ℤ, F (s, 2 * π) - F (s, 0) = k * (2 * π * Complex.I) := by
    intro s
    have : Complex.exp (F (s, 2 * π)) = Complex.exp (F (s, 0)) := by
      rw [hF', hF']
      simpa using hper s 0
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
    exact ⟨k, by rw [hk]; ring⟩
  have hD01 := eq_of_continuous_of_forall_exists_int_mul hD hDint 0 1
  -- a loop `t ↦ c * exp (i k t)` has increment `2 π i k`
  have key : ∀ (s : ℝ) (k : ℤ) (c : ℂ), (∀ t : ℝ, H (s, t) = c * Complex.exp (k * t * Complex.I)) →
      F (s, 2 * π) - F (s, 0) = k * (2 * π * Complex.I) := by
    intro s k c hs
    have hc : c ≠ 0 := by
      intro h0
      apply hne (s, 0)
      rw [hs 0, h0, zero_mul]
    have hG : Continuous fun t : ℝ => F (s, t) - k * t * Complex.I - F (s, 0) := by
      fun_prop
    have hGint : ∀ t : ℝ, ∃ j : ℤ,
        F (s, t) - k * t * Complex.I - F (s, 0) = j * (2 * π * Complex.I) := by
      intro t
      have h1 : Complex.exp (F (s, t) - k * t * Complex.I) = Complex.exp (F (s, 0)) := by
        rw [Complex.exp_sub, hF', hF', hs t, hs 0]
        have hexp : Complex.exp (k * t * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        field_simp
      obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
      exact ⟨j, by rw [hj]; ring⟩
    have hG1 := eq_of_continuous_of_forall_exists_int_mul hG hGint (2 * π) 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, sub_self] at hG1
    have h2 : F (s, 2 * π) - F (s, 0) = k * ((2 * π : ℝ) : ℂ) * Complex.I := by
      linear_combination hG1
    rw [h2]
    push_cast
    ring
  have h0 := key 0 m a hstart
  have h1 := key 1 n b hend
  rw [h0, h1] at hD01
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : (m : ℂ) = n := mul_right_cancel₀ h2pi hD01
  exact_mod_cast h3

/-- There is no continuous family of `2π`-periodic loops in the punctured plane from the circle
`t ↦ exp (i t)` to the reversed circle `t ↦ exp (-i t)`. -/
theorem not_exists_annulus_circle_reverse (H : ℝ × ℝ → ℂ) (hH : Continuous H)
    (hne : ∀ p, H p ≠ 0) (hper : ∀ s t, H (s, t + 2 * π) = H (s, t))
    (hstart : ∀ t : ℝ, H (0, t) = Complex.exp (t * Complex.I))
    (hend : ∀ t : ℝ, H (1, t) = Complex.exp (-t * Complex.I)) : False := by
  have h := eq_of_annulus_winding 1 (-1) 1 1 H hH hne hper
    (fun t => by rw [hstart t]; push_cast; ring_nf)
    (fun t => by rw [hend t]; push_cast; ring_nf)
  omega

end Complex
