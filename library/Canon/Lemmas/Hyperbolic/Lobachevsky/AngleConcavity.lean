import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity

/-!
# The volume of an ideal tetrahedron is concave in its angles

The volume of an ideal tetrahedron is the sum of the Lobachevsky functions of three angles with sum
`π`.  Its second derivative is a negative definite form on the directions with sum `0`.

## Main results

* `Hyperbolic.cot_form_nonneg`: the form of the cotangents.
* `Hyperbolic.sum_lobachevsky_add_le`: concavity at the midpoint.
-/

open Real Set

namespace Hyperbolic

/-- The cotangents of the angles of a triangle are a positive form on the vectors with sum `0`. -/
theorem cot_form_nonneg {a b c x y z : ℝ} (ha : 0 < sin a) (hb : 0 < sin b) (hc : 0 < sin c)
    (h : a + b + c = π) (h0 : x + y + z = 0) :
    0 ≤ cos a / sin a * x ^ 2 + cos b / sin b * y ^ 2 + cos c / sin c * z ^ 2 := by
  obtain rfl : c = π - (a + b) := by linarith
  obtain rfl : z = -(x + y) := by linarith
  rw [sin_pi_sub, sin_add] at hc
  have e : cos a / sin a * x ^ 2 + cos b / sin b * y ^ 2 +
      cos (π - (a + b)) / sin (π - (a + b)) * (-(x + y)) ^ 2 =
      ((cos a * sin b * x - cos b * sin a * y) ^ 2 + (sin a * sin b * (x + y)) ^ 2) /
        (sin a * sin b * (sin a * cos b + cos a * sin b)) := by
    rw [sin_pi_sub, cos_pi_sub, sin_add, cos_add]
    field_simp
    ring
  rw [e]
  positivity

/-- **The volume of an ideal tetrahedron is concave** in its angles. -/
theorem sum_lobachevsky_add_le {a b : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsa : ∑ i, a i = π) (hsb : ∑ i, b i = π) :
    ∑ i, lobachevsky (a i) + ∑ i, lobachevsky (b i) ≤
      2 * ∑ i, lobachevsky ((a i + b i) / 2) := by
  set m : Fin 3 → ℝ := fun i => (a i + b i) / 2 with hm
  set d : Fin 3 → ℝ := fun i => (a i - b i) / 2 with hd
  rw [Fin.sum_univ_three] at hsa hsb
  have hlt : ∀ i, a i < π ∧ b i < π := fun i => by
    have h1 := ha 0; have h2 := ha 1; have h3 := ha 2
    have h4 := hb 0; have h5 := hb 1; have h6 := hb 2
    fin_cases i <;> constructor <;> dsimp <;> linarith
  have hsin : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i, 0 < sin (m i + t * d i) ∧ 0 < sin (m i + t * -d i) := by
    intro t ht i
    have e1 : m i + t * d i = (1 + t) / 2 * a i + (1 - t) / 2 * b i := by rw [hm, hd]; ring
    have e2 : m i + t * -d i = (1 - t) / 2 * a i + (1 + t) / 2 * b i := by rw [hm, hd]; ring
    have h1 : 0 < (1 + t) / 2 := by linarith [ht.1]
    have h2 : 0 < (1 - t) / 2 := by linarith [ht.2]
    rw [e1, e2]
    constructor <;> refine sin_pos_of_pos_of_lt_pi ?_ ?_ <;>
      nlinarith [mul_pos h1 (ha i), mul_pos h1 (hb i), mul_pos h2 (ha i), mul_pos h2 (hb i),
        mul_lt_mul_of_pos_left (hlt i).1 h1, mul_lt_mul_of_pos_left (hlt i).1 h2,
        mul_lt_mul_of_pos_left (hlt i).2 h1, mul_lt_mul_of_pos_left (hlt i).2 h2]
  have key := le_apply_zero_of_even_concave
    (f := fun t => ∑ i, (lobachevsky (m i + t * d i) + lobachevsky (m i + t * -d i)))
    (f' := fun t => ∑ i, (-(d i * log (2 * sin (m i + t * d i))) +
      -(-d i * log (2 * sin (m i + t * -d i)))))
    (f'' := fun t => ∑ i, (-(d i * (d i * (cos (m i + t * d i) / sin (m i + t * d i)))) +
      -(-d i * (-d i * (cos (m i + t * -d i) / sin (m i + t * -d i)))))) ?_ ?_ ?_ ?_ ?_
  · have h1 := key.2 1 (by norm_num)
    have e1 : ∀ i, m i + 1 * d i = a i := fun i => by rw [hm, hd]; ring
    have e2 : ∀ i, m i + 1 * -d i = b i := fun i => by rw [hm, hd]; ring
    simp only [e1, e2, zero_mul, add_zero, Finset.sum_add_distrib, ← two_mul] at h1
    rwa [← Finset.mul_sum] at h1
  · exact (continuous_finsetSum _ fun i _ => (lobachevsky_continuous.comp (by fun_prop)).add
      (lobachevsky_continuous.comp (by fun_prop))).continuousOn
  · intro t ht
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_lobachevsky_line (hsin t ht i).1.ne').add
      (hasDerivAt_lobachevsky_line (hsin t ht i).2.ne')
  · intro t ht
    exact HasDerivAt.fun_sum fun i _ =>
      (((hasDerivAt_log_two_mul_sin_line (hsin t ht i).1.ne').const_mul (d i)).neg).add
        (((hasDerivAt_log_two_mul_sin_line (hsin t ht i).2.ne').const_mul (-d i)).neg)
  · intro t ht
    have hs := hsin t ht
    have h0 : d 0 + d 1 + d 2 = 0 := by rw [hd]; linarith
    have hm1 : m 0 + m 1 + m 2 = π := by rw [hm]; linarith
    have h1 := cot_form_nonneg (hs 0).1 (hs 1).1 (hs 2).1 (by linear_combination hm1 + t * h0) h0
    have h2 := cot_form_nonneg (hs 0).2 (hs 1).2 (hs 2).2 (by linear_combination hm1 - t * h0) h0
    rw [Fin.sum_univ_three]
    linarith
  · intro t
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [neg_mul, mul_neg, neg_neg]
    ring

end Hyperbolic
