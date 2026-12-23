/-
Positive rational functions and rational functions that are positive at positive points.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun
import Canon.Published3.Cluster.PositiveRational

/-!
# Positive rational functions

The proofs about Donaldson-Thomas transformations use quotients of polynomials that are positive at
all points with positive coordinates.  A positive rational function, a quotient of polynomials with
positive coefficients, is one of these quotients, but `(x - 1)² + y` is only the former.

## Main results

* `Published3.Links.PositiveRational.isPositiveRational`: positive rational functions of finitely
  many coordinates are quotients of polynomials positive at positive points.
* `Published3.Links.PositiveRational.not_isPositiveRational`: the converse fails.
* `Published3.Links.PositiveRational.setOf_isPositiveRational_ssubset`: the positive rational
  functions of two coordinates are a proper part of these quotients.
-/

open MvPolynomial

namespace Published3.Links.PositiveRational

variable {I : Type*}

/-- A non-zero polynomial with coefficients in the natural numbers is positive at positive
points. -/
theorem aeval_pos {a : MvPolynomial I ℕ} (ha : a ≠ 0) {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    0 < aeval x a := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_pos (fun m hm => mul_pos ?_ (Finset.prod_pos fun i _ => pow_pos (hx i) _))
    (support_nonempty.2 ha)
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (mem_support_iff.1 hm))

/-- **A positive rational function of finitely many coordinates is a quotient of polynomials that
are positive at positive points.** -/
theorem isPositiveRational [Finite I] {f : ∀ (K : Type) [Field K], (I → K) → K}
    (hf : Published3.IsPositiveRational f) :
    GarsideBaxter.DonaldsonThomas.IsPositiveRational fun K _ _ x => f K x := by
  obtain ⟨_⟩ := nonempty_fintype I
  obtain ⟨a, b, ha, hb, h⟩ := hf
  refine ⟨map (algebraMap ℕ ℚ) a * map (algebraMap ℕ ℚ) b * ∏ i, X i, map (algebraMap ℕ ℚ) a,
    map (algebraMap ℕ ℚ) b, fun x hx => ?_, fun K _ _ x hq => ?_⟩
  · simp only [map_mul, map_prod, aeval_X, aeval_map_algebraMap]
    have h1 := aeval_pos ha hx
    have h2 := aeval_pos hb hx
    exact ⟨mul_pos (mul_pos h1 h2) (Finset.prod_pos fun i _ => hx i), h1, h2⟩
  · simp only [map_mul, map_prod, aeval_X, aeval_map_algebraMap, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff] at hq ⊢
    exact ⟨hq.1.1, hq.1.2, h K x (fun i => hq.2 i (Finset.mem_univ i)) hq.1.2⟩

/-- Doubling the first coordinate multiplies the value of a polynomial with coefficients in the
natural numbers by at least `1` and by a bounded factor. -/
theorem aeval_two_le (a : MvPolynomial (Fin 2) ℕ) {t : ℝ} (ht : 0 < t) :
    aeval (![1, t] : Fin 2 → ℝ) a ≤ aeval (![2, t] : Fin 2 → ℝ) a ∧
      aeval (![2, t] : Fin 2 → ℝ) a ≤ 2 ^ a.totalDegree * aeval (![1, t] : Fin 2 → ℝ) a := by
  have h : ∀ s : ℝ, aeval (![s, t] : Fin 2 → ℝ) a =
      ∑ m ∈ a.support, s ^ m 0 * (((coeff m a : ℕ) : ℝ) * t ^ m 1) := fun s => by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_two]
    exact mul_left_comm _ _ _
  rw [h, h, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun m _ => ?_, Finset.sum_le_sum fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one one_le_two _) (by positivity)
  · rw [one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
      ((Finsupp.le_degree 0 m).trans (le_totalDegree hm))) (by positivity)

/-- **The polynomial `(x - 1)² + y` is positive at positive points, but no positive rational
function.** -/
theorem not_isPositiveRational :
    (GarsideBaxter.DonaldsonThomas.IsPositiveRational fun K _ _ (x : Fin 2 → K) =>
      (x 0 - 1) ^ 2 + x 1) ∧
      ¬ Published3.IsPositiveRational fun K _ (x : Fin 2 → K) => (x 0 - 1) ^ 2 + x 1 := by
  constructor
  · refine ⟨(X 0 - 1) ^ 2 + X 1, (X 0 - 1) ^ 2 + X 1, 1, fun x hx => ?_, fun K _ _ x hq => ?_⟩
    · have := hx 1
      simp only [map_add, map_pow, map_sub, aeval_X, map_one]
      exact ⟨by positivity, by positivity, one_pos⟩
    · simp only [map_add, map_pow, map_sub, aeval_X, map_one] at hq ⊢
      exact ⟨hq, one_ne_zero, (div_one _).symm⟩
  · rintro ⟨a, b, -, hb, h⟩
    obtain ⟨t, ht, hta⟩ : ∃ t : ℝ, 0 < t ∧ 2 ^ a.totalDegree * t = 1 :=
      ⟨(2 ^ a.totalDegree)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
    have key : ∀ s : ℝ, 0 < s → 0 < aeval (![s, t] : Fin 2 → ℝ) b ∧
        ((s - 1) ^ 2 + t) * aeval (![s, t] : Fin 2 → ℝ) b = aeval (![s, t] : Fin 2 → ℝ) a := by
      intro s hs
      have hp : ∀ i, 0 < (![s, t] : Fin 2 → ℝ) i := by
        intro i
        fin_cases i
        exacts [hs, ht]
      have h1 := aeval_pos hb hp
      exact ⟨h1, (eq_div_iff h1.ne').1 (h ℝ _ (fun i => (hp i).ne') h1.ne')⟩
    obtain ⟨h1, e1⟩ := key 1 one_pos
    obtain ⟨h2, e2⟩ := key 2 two_pos
    have h3 := (aeval_two_le a ht).2
    have h4 := (aeval_two_le b ht).1
    have h5 : 2 ^ a.totalDegree * (((1 - 1) ^ 2 + t) * aeval (![1, t] : Fin 2 → ℝ) b) =
        aeval (![1, t] : Fin 2 → ℝ) b := by
      linear_combination aeval (![1, t] : Fin 2 → ℝ) b * hta
    rw [← e1, ← e2, h5] at h3
    nlinarith [mul_pos ht h2]

/-- **The positive rational functions of two coordinates are a proper part** of the quotients of
polynomials that are positive at positive points. -/
theorem setOf_isPositiveRational_ssubset :
    {f : ∀ (K : Type) [Field K], (Fin 2 → K) → K | Published3.IsPositiveRational f} ⊂
      {f | GarsideBaxter.DonaldsonThomas.IsPositiveRational fun K _ _ x => f K x} :=
  ⟨fun _ hf => isPositiveRational hf,
    fun h => not_isPositiveRational.2 (h not_isPositiveRational.1)⟩

end Published3.Links.PositiveRational
