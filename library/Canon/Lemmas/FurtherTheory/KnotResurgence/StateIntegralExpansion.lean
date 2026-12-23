/-
The expansions in `ε` of deformed sums built on the series of the state integrals.
-/
import Canon.KnotResurgence.QDifference
import Canon.Lemmas.KnotResurgence.StateIntegralPrinted
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Deformed sums of the series of the state integrals

The terms of the series of a state integral are rational functions of `q` and `x = e^z` that
inversion of both interchanges.  So one list of deformed sums, the series at `t ε` times a
combination of exponentials, has as its total a deformed series in `q` inside the unit circle and
one in `q⁻¹` outside.

## Main results

* `FurtherTheory.StateIntegralExpansion.rationalTerm_inv`: the inversion relation.
* `FurtherTheory.StateIntegralExpansion.hasDerivatives_expansionSums`: the derivatives of these sums
  are those of any analytic function equal to the total near `ε = 0`.
* `FurtherTheory.StateIntegralExpansion.derivatives_product`: the first of them.
-/

noncomputable section

open Complex Filter Metric QDifference StateIntegralDescendant

open scoped Topology Real

namespace FurtherTheory.StateIntegralExpansion

variable {q : ℂ} {A B : ℕ}

/-- The factor `1 - e^(k ε)`, as a quotient of two factors. -/
def linearFactors (k : ℤ) : List (Factor 1) :=
  [{ form := 0, shift := -1, slope := k, power := 1 },
    { form := 0, shift := 0, slope := k, power := -1 }]

/-- Factors without an index at the slopes `t` and `-t`. -/
def symmetricFactors (t e : ℤ) : List (Factor 1) :=
  [{ form := 0, shift := 0, slope := t, power := e },
    { form := 0, shift := 0, slope := -t, power := e }]

/-- The series at `t ε` times a rational number and further factors. -/
abbrev scaledSum (A B : ℕ) (t : ℤ) (a : ℚ) (extra : List (Factor 1)) : DeformedSum where
  s := 1
  coeff := a
  quad := ![![0, 1], ![0, (A : ℤ)]]
  lin := 0
  const := 0
  sign := ![0, (A : ℤ)]
  weight := ![t, t * A]
  factors := { form := ![0, 1], shift := 0, slope := t, power := (B : ℤ) } :: extra

/-- The sums with the total `(1 + ∑ a (1 - e^(kε))) (N(t ε) N(-t ε))^e S(t ε)`. -/
def expansionSums (A B : ℕ) (t e : ℤ) (L : List (ℚ × ℤ)) : List DeformedSum :=
  scaledSum A B t 1 (symmetricFactors t e) ::
    L.map fun x => scaledSum A B t x.1 (symmetricFactors t e ++ linearFactors x.2)

/-- The exponential multiplier. -/
def multiplier (L : List (ℚ × ℤ)) (ε : ℂ) : ℂ :=
  1 + (L.map fun x => (x.1 : ℂ) * (1 - exp ((x.2 : ℂ) * ε))).sum

/-- The multiplier outside the unit circle. -/
def outerMultiplier (L : List (ℚ × ℤ)) (t e : ℤ) (k : ℕ) (ε : ℂ) : ℂ :=
  multiplier L ε * exp (e * t * ε) * dslope exp 0 (t * ε) ^ k

/-- The term `(-x)^(A n) q^(A n(n+1)/2 + m n) x^m / (q x; q)ₙ^B` at `x = e^z`. -/
def rationalTerm (A B : ℕ) (q : ℂ) (m : ℤ) (n : ℕ) (z : ℂ) : ℂ :=
  (-1) ^ (A * n) * q ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n) * exp (z * (m + A * n)) /
    (∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp z)) ^ B

/-- The series of these terms times the power of the infinite product. -/
def normalisedSeries (A B : ℕ) (q : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  normalisedProduct q z ^ B * ∑' n, rationalTerm A B q m n z

/-- Inside the unit circle the normalised product is the first quotient. -/
theorem normalisedProduct_of_norm_lt (hq : ‖q‖ < 1) (z : ℂ) :
    normalisedProduct q z = tail q 0 z := by
  simp [normalisedProduct, hq, tail, add_comm 1]

/-- Outside it is the reciprocal of the one at the inverse nome times `(e^z - 1) / z`. -/
theorem normalisedProduct_of_one_lt (hq : 1 < ‖q‖) (z : ℂ) :
    normalisedProduct q z = (dslope exp 0 z * tail q⁻¹ 0 z)⁻¹ := by
  rw [normalisedProduct, if_neg (not_lt.2 hq.le), mul_inv, tail, inv_div]
  simp [add_comm 1]

/-- The quotient `tail` is the first one divided by a finite product. -/
theorem tail_mul_prod (hq : ‖q‖ < 1) (n : ℕ) (ε : ℂ) :
    tail q n ε * ∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp ε) = tail q 0 ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, tail_eq_mul hq n ε]
    ring

/-- Where `‖q e^ε‖ < 1` the finite products do not vanish. -/
theorem prod_ne_zero (hq : ‖q‖ < 1) {ε : ℂ} (h : ‖q * exp ε‖ < 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp ε) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun e => by
    have h1 : (1 : ℝ) = ‖q‖ ^ i * ‖q * exp ε‖ := by
      rw [← norm_pow, ← norm_mul, ← mul_assoc, ← pow_succ, ← e, norm_one]
    have := mul_le_of_le_one_left (norm_nonneg (q * exp ε))
      (pow_le_one₀ (n := i) (norm_nonneg q) hq.le)
    linarith

/-- Inside the unit circle the terms are the summands of the deformed series. -/
theorem tail_pow_mul_rationalTerm (hq : ‖q‖ < 1) {z : ℂ} (h : ‖q * exp z‖ < 1) (m : ℤ) (n : ℕ) :
    tail q 0 z ^ B * rationalTerm A B q m n z = term A B q m n z := by
  have hn := pow_ne_zero B (prod_ne_zero hq h n)
  rw [rationalTerm, term, ← tail_mul_prod hq n, mul_pow]
  generalize (∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp z)) ^ B = P at hn ⊢
  field_simp

/-- **The inversion relation**: the terms for `A` at `q` and `x` are those for `B - A` at `q⁻¹` and
`x⁻¹`, with `-m` for `m`. -/
theorem rationalTerm_inv (hq : q ≠ 0) (A A' : ℕ) (m : ℤ) (n : ℕ) (z : ℂ) :
    rationalTerm A (A + A') q m n z = rationalTerm A' (A + A') q⁻¹ (-m) n (-z) := by
  have hp : ∀ N : ℕ, ∏ i ∈ Finset.range N, (1 - q⁻¹ ^ (i + 1) * exp (-z)) =
      (-exp (-z)) ^ N * q⁻¹ ^ (N * (N + 1) / 2) *
        ∏ i ∈ Finset.range N, (1 - q ^ (i + 1) * exp z) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        show (N + 1) * (N + 1 + 1) / 2 = N * (N + 1) / 2 + (N + 1) by
          rw [show (N + 1) * (N + 1 + 1) = N * (N + 1) + (N + 1) * 2 by ring,
            Nat.add_mul_div_right _ _ two_pos],
        pow_succ (-exp (-z)), exp_neg]
      simp only [inv_pow, pow_add, pow_one]
      have := pow_ne_zero N hq
      have := pow_ne_zero (N * (N + 1) / 2) hq
      have := exp_ne_zero z
      field_simp
      ring_nf
  have hc : ((-exp (-z)) ^ n * q⁻¹ ^ (n * (n + 1) / 2)) ^ (A + A') ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (exp_ne_zero _)))
      (pow_ne_zero _ (inv_ne_zero hq)))
  have e1 : (-1) ^ (A * n) * exp (z * (m + A * n)) * (-exp (-z)) ^ (n * (A + A')) =
      (-1) ^ (A' * n) * exp (-z * ((-m : ℤ) + A' * n)) := by
    have h1 : (-1 : ℂ) ^ (A * n) * (-1) ^ (n * (A + A')) = (-1) ^ (A' * n) := by
      rw [show n * (A + A') = A * n + A' * n by ring, pow_add, ← mul_assoc, ← mul_pow]
      simp
    have h2 : exp (z * (m + A * n)) * exp (-z) ^ (n * (A + A')) =
        exp (-z * ((-m : ℤ) + A' * n)) := by
      rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
    rw [neg_pow, ← h1, ← h2]
    ring
  have e2 : q ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n) *
      q⁻¹ ^ (n * (n + 1) / 2 * (A + A')) =
      q⁻¹ ^ (((A' * (n * (n + 1) / 2) : ℕ) : ℤ) + -m * n) := by
    rw [← zpow_natCast q⁻¹, inv_zpow', inv_zpow', ← zpow_add₀ hq]
    generalize n * (n + 1) / 2 = T
    congr 1
    push_cast
    ring
  rw [rationalTerm, rationalTerm, hp, mul_pow _ (∏ i ∈ Finset.range n, (1 - q ^ (i + 1) * exp z)),
    ← mul_div_mul_left _ _ hc]
  refine congrArg (· / _) ?_
  rw [← e2, mul_right_comm _ (_ * _) (exp _), ← e1, mul_pow, ← pow_mul, ← pow_mul]
  ring

/-- For small `ε` the hypothesis of `prod_ne_zero` holds. -/
theorem eventually_norm_mul_exp_lt (hq : ‖q‖ < 1) (t : ℂ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ‖q * exp (t * ε)‖ < 1 :=
  (by fun_prop : Continuous fun ε : ℂ => ‖q * exp (t * ε)‖).continuousAt.eventually_lt
    continuousAt_const (by simpa using hq)

/-- The total of `expansionSums`. -/
def total (A B : ℕ) (q : ℂ) (t e : ℤ) (L : List (ℚ × ℤ)) (m : ℤ) (ε : ℂ) : ℂ :=
  multiplier L ε * (normalisedProduct q (t * ε) * normalisedProduct q (-t * ε)) ^ e *
    normalisedSeries A B q m (t * ε)

/-- The function `(e^z - 1) / z` is entire. -/
theorem differentiable_dslope_exp : Differentiable ℂ (dslope exp 0) :=
  differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 differentiable_exp.differentiableOn)

/-- It is `1` at `0`. -/
theorem dslope_exp_zero : dslope exp 0 0 = 1 := by simp

/-- At `ε = 0` the quotient is the reciprocal of `(q; q)ₙ`. -/
theorem tail_at_zero (hq : ‖q‖ < 1) (n : ℕ) :
    tail q n 0 = (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [tail_zero hq] using tail_mul_prod hq n 0)

/-- For small `ε` the products at the index `0` do not vanish. -/
theorem eventually_tail_ne_zero (hq : ‖q‖ < 1) (k : ℂ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), tail q 0 (k * ε) ≠ 0 := by
  have h : ContinuousAt (tail q 0) (k * 0) := by
    rw [mul_zero]
    exact (differentiableOn_tail hq 0).continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
  exact (h.comp (continuousAt_const.mul continuousAt_id)).eventually_ne
    (by simp [tail_zero hq])

/-- The inverse of a nome outside the unit circle lies inside. -/
theorem norm_inv_lt (hq : 1 < ‖q‖) : ‖q⁻¹‖ < 1 := by
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq

/-- For small `ε` the normalised products do not vanish. -/
theorem eventually_normalisedProduct_ne_zero (hq : ‖q‖ ≠ 1) (k : ℂ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), normalisedProduct q (k * ε) ≠ 0 := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · simpa only [normalisedProduct_of_norm_lt hq] using eventually_tail_ne_zero hq k
  · have h : ContinuousAt (fun ε => dslope exp 0 (k * ε)) 0 :=
      (differentiable_dslope_exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt
    filter_upwards [eventually_tail_ne_zero (norm_inv_lt hq) k,
      h.eventually_ne (y := 0) (by simp)] with ε h1 h2
    rw [normalisedProduct_of_one_lt hq]
    exact inv_ne_zero (mul_ne_zero h2 h1)

/-- Scaling keeps small parameters in the unit ball. -/
theorem eventually_mul_mem_ball (t : ℂ) : ∀ᶠ ε in 𝓝 (0 : ℂ), t * ε ∈ ball (0 : ℂ) 1 :=
  ((continuous_const.mul continuous_id).tendsto' (0 : ℂ) 0 (mul_zero t)).eventually
    (ball_mem_nhds 0 one_pos)

/-- The series of the rational terms converges inside the unit circle. -/
theorem eventually_summable_of_norm_lt (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (t : ℂ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), Summable fun n => ‖rationalTerm A B q m n (t * ε)‖ := by
  filter_upwards [eventually_mul_mem_ball t, eventually_norm_mul_exp_lt hq' t,
    eventually_tail_ne_zero hq' t] with ε h1 h2 h3
  refine ((summable_term (B := B) hA hq hq' m h1).mul_left ‖tail q 0 (t * ε) ^ B‖⁻¹).congr
    fun n => ?_
  rw [← tail_pow_mul_rationalTerm hq' h2, norm_mul, inv_mul_cancel_left₀]
  exact norm_ne_zero_iff.2 (pow_ne_zero B h3)

/-- The series of the rational terms converges on both sides of the unit circle. -/
theorem eventually_summable {A A' : ℕ} (hA : 0 < A) (hA' : 0 < A') (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (m : ℤ) (t : ℂ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), Summable fun n => ‖rationalTerm A (A + A') q m n (t * ε)‖ := by
  rcases lt_or_gt_of_ne hq' with hq' | hq'
  · exact eventually_summable_of_norm_lt hA hq hq' m t
  · simpa only [rationalTerm_inv hq, ← neg_mul] using
      eventually_summable_of_norm_lt hA' (inv_ne_zero hq) (norm_inv_lt hq') (-m) (-t)

/-- The summand of `scaledSum`. -/
theorem summand_scaledSum (q ε : ℂ) (t : ℤ) (a : ℚ) (extra : List (Factor 1)) (m : ℤ)
    (n : Fin 1 → ℕ) :
    (scaledSum A B t a extra).summand q ε ((scaledSum A B t a extra).index m n) =
      a * rationalTerm A B q m (n 0) (t * ε) *
        (extra.map fun F => F.value q ε ((scaledSum A B t a extra).index m n)).prod := by
  have hexp : (scaledSum A B t a extra).exponent ((scaledSum A B t a extra).index m n) =
      ((A * (n 0 * (n 0 + 1) / 2) : ℕ) : ℤ) + m * n 0 := by
    simp [DeformedSum.exponent, DeformedSum.index, Fin.sum_univ_succ,
      show Finset.Ioi (0 : Fin (1 + 1)) = {1} by decide]
  have hsign : ∑ i, (scaledSum A B t a extra).sign i * (scaledSum A B t a extra).index m n i =
      ((A * n 0 : ℕ) : ℤ) := by
    simp [DeformedSum.index, Fin.sum_univ_succ]
  have hw : ε * ∑ i, ((scaledSum A B t a extra).weight i *
      (scaledSum A B t a extra).index m n i : ℂ) = t * ε * (m + A * n 0) := by
    simp [DeformedSum.index, Fin.sum_univ_succ]; ring
  have hF : ({ form := ![0, 1], shift := 0, slope := t, power := (B : ℤ) } : Factor 1).value q ε
      ((scaledSum A B t a extra).index m n) =
        ((∏ i ∈ Finset.range (n 0), (1 - q ^ (i + 1) * exp (t * ε))) ^ B)⁻¹ := by
    simp [Factor.value, DeformedSum.index, Fin.sum_univ_succ]
  rw [DeformedSum.summand, hexp, hsign, hw, zpow_natCast, rationalTerm]
  simp only [List.map_cons, List.prod_cons, hF]
  ring

/-- The prefactor of `scaledSum`. -/
theorem prefactor_scaledSum (q ε : ℂ) (t : ℤ) (a : ℚ) (extra : List (Factor 1)) :
    (scaledSum A B t a extra).prefactor q ε = normalisedProduct q (t * ε) ^ B *
      (extra.map fun F => normalisedProduct q (F.slope * ε) ^ F.power).prod := by
  simp [DeformedSum.prefactor]

/-- Near `ε = 0` the sums converge absolutely to the total. -/
theorem eventually_total {A A' : ℕ} (hA : 0 < A) (hA' : 0 < A') (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (t e : ℤ) (L : List (ℚ × ℤ)) (m : ℤ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      (∀ D ∈ expansionSums A (A + A') t e L,
        Summable fun v : Fin D.s → ℕ => ‖D.summand q ε (D.index m v)‖) ∧
      ((expansionSums A (A + A') t e L).map fun D =>
        D.prefactor q ε * ∑' v : Fin D.s → ℕ, D.summand q ε (D.index m v)).sum =
          total A (A + A') q t e L m ε := by
  have hL : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ k ∈ (L.map Prod.snd).toFinset,
      normalisedProduct q ((k : ℂ) * ε) ≠ 0 :=
    (eventually_all_finset _).2 fun k _ => eventually_normalisedProduct_ne_zero hq' (k : ℂ)
  filter_upwards [eventually_summable hA hA' hq hq' m (t : ℂ), hL] with ε hs hk
  have hbase : Summable fun n : Fin 1 → ℕ => ‖rationalTerm A (A + A') q m (n 0) (t * ε)‖ :=
    hs.comp_injective (Equiv.funUnique (Fin 1) ℕ).injective
  have hser : ∑' n : Fin 1 → ℕ, rationalTerm A (A + A') q m (n 0) (t * ε) =
      ∑' n, rationalTerm A (A + A') q m n (t * ε) :=
    (Equiv.funUnique (Fin 1) ℕ).tsum_eq fun n => rationalTerm A (A + A') q m n (t * ε)
  have h0 : ∀ n : Fin 1 → ℕ, (scaledSum A (A + A') t 1 (symmetricFactors t e)).summand q ε
      ((scaledSum A (A + A') t 1 (symmetricFactors t e)).index m n) =
      rationalTerm A (A + A') q m (n 0) (t * ε) := fun n => by
    rw [summand_scaledSum]; simp [symmetricFactors, Factor.value]
  have h1 : ∀ (x : ℚ × ℤ) (n : Fin 1 → ℕ),
      (scaledSum A (A + A') t x.1 (symmetricFactors t e ++ linearFactors x.2)).summand q ε
        ((scaledSum A (A + A') t x.1 (symmetricFactors t e ++ linearFactors x.2)).index m n) =
      rationalTerm A (A + A') q m (n 0) (t * ε) * (x.1 * (1 - exp (x.2 * ε))) := fun x n => by
    rw [summand_scaledSum]; simp [symmetricFactors, linearFactors, Factor.value]; ring
  refine ⟨fun D hD => ?_, ?_⟩
  · simp only [expansionSums, List.mem_cons, List.mem_map] at hD
    obtain rfl | ⟨x, hx, rfl⟩ := hD
    · exact hbase.congr fun n => by rw [h0]
    · exact (hbase.mul_right ‖(x.1 : ℂ) * (1 - exp (x.2 * ε))‖).congr
        fun n => by rw [h1 x]; exact (norm_mul _ _).symm
  · simp only [expansionSums, List.map_cons, List.map_map, List.sum_cons]
    rw [tsum_congr h0, hser,
      List.map_congr_left (g := fun x : ℚ × ℤ =>
        (normalisedProduct q (t * ε) * normalisedProduct q (-t * ε)) ^ e *
          normalisedSeries A (A + A') q m (t * ε) * ((x.1 : ℂ) * (1 - exp (x.2 * ε))))
        fun x hx => by
          have := hk x.2 (by simpa using ⟨x.1, hx⟩)
          simp only [Function.comp_def]
          rw [tsum_congr (h1 x), tsum_mul_right, hser, normalisedSeries, prefactor_scaledSum]
          simp [symmetricFactors, linearFactors, mul_zpow, this]
          ring,
      List.sum_map_mul_left, total, multiplier, normalisedSeries, prefactor_scaledSum]
    simp [symmetricFactors, mul_zpow]
    ring

/-- The product of the quotients at `t ε` and `-t ε`. -/
def sym (q : ℂ) (t : ℤ) (ε : ℂ) : ℂ := tail q 0 (t * ε) * tail q 0 (-t * ε)

/-- Inside the unit circle the normalised series is the deformed series. -/
theorem normalisedSeries_of_norm_lt (hq : ‖q‖ < 1) {z : ℂ} (h : ‖q * exp z‖ < 1) (m : ℤ) :
    normalisedSeries A B q m z = series A B q m z := by
  simp only [normalisedSeries, normalisedProduct_of_norm_lt hq, ← tsum_mul_left,
    tail_pow_mul_rationalTerm hq h, series]

/-- The total inside the unit circle. -/
theorem eventually_total_of_norm_lt (hq : ‖q‖ < 1) (t e : ℤ) (L : List (ℚ × ℤ)) (m : ℤ) :
    total A B q t e L m =ᶠ[𝓝 0] fun ε =>
      multiplier L ε * sym q t ε ^ e * series A B q m (t * ε) := by
  filter_upwards [eventually_norm_mul_exp_lt hq t] with ε h
  rw [total, normalisedSeries_of_norm_lt hq h, normalisedProduct_of_norm_lt hq,
    normalisedProduct_of_norm_lt hq, sym]

/-- The values of `(e^z - 1) / z` at `z` and `-z`. -/
theorem dslope_exp_neg (z : ℂ) : dslope exp 0 (-z) = exp (-z) * dslope exp 0 z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [dslope_of_ne _ (neg_ne_zero.2 hz), dslope_of_ne _ hz, slope_def_field, slope_def_field,
      exp_neg]
    have := exp_ne_zero z
    simp
    field_simp
    ring

/-- **The total outside the unit circle** comes from the deformed series for `B - A` at the inverse
nome, at `-m` and `-ε`. -/
theorem eventually_total_of_one_lt {A A' : ℕ} (hq : q ≠ 0) (hq' : 1 < ‖q‖) (t e : ℤ) (k : ℕ)
    (hk : -2 * e = (A + A' : ℕ) + k) (L : List (ℚ × ℤ)) (m : ℤ) :
    total A (A + A') q t e L m =ᶠ[𝓝 0] fun ε => outerMultiplier L t e k ε *
      sym q⁻¹ t ε ^ (e + k) * series A' (A + A') q⁻¹ (-m) (-t * ε) := by
  have hp := norm_inv_lt hq'
  have hd : ContinuousAt (fun ε => dslope exp 0 (t * ε)) 0 :=
    (differentiable_dslope_exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt
  filter_upwards [eventually_norm_mul_exp_lt hp (-t), eventually_tail_ne_zero hp t,
    eventually_tail_ne_zero hp (-t), hd.eventually_ne (y := 0) (by simp)] with ε h h1 h2 h3
  have hs : ∑' n, rationalTerm A (A + A') q m n (t * ε) =
      (tail q⁻¹ 0 (-t * ε) ^ (A + A'))⁻¹ * series A' (A + A') q⁻¹ (-m) (-t * ε) := by
    rw [series, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [rationalTerm_inv hq, ← neg_mul, ← tail_pow_mul_rationalTerm hp h,
      inv_mul_cancel_left₀ (pow_ne_zero _ h2)]
  rw [total, normalisedSeries, hs, normalisedProduct_of_one_lt hq', normalisedProduct_of_one_lt hq',
    neg_mul, dslope_exp_neg, sym, neg_mul, outerMultiplier]
  rw [neg_mul] at h2
  have he : exp (-(t * ε)) ≠ 0 := exp_ne_zero _
  have hx : exp (e * t * ε) = exp (-(t * ε)) ^ (-e) := by
    rw [← exp_int_mul]; push_cast; ring_nf
  rw [hx, ← zpow_natCast (_ : ℂ) (A + A'), ← zpow_natCast (_ : ℂ) (A + A'),
    ← zpow_natCast (_ : ℂ) k,
    show ((A + A' : ℕ) : ℤ) = -2 * e - k by omega]
  generalize exp (-(t * ε)) = u at *
  generalize dslope exp 0 (t * ε) = d at *
  generalize tail q⁻¹ 0 (t * ε) = x at *
  generalize tail q⁻¹ 0 (-(t * ε)) = y at *
  have ed : d ^ (-e) * d ^ (-e) * d ^ (2 * e + k) = d ^ (k : ℤ) := by
    rw [← zpow_add₀ h3, ← zpow_add₀ h3]; ring_nf
  have ex : x ^ (-e) * x ^ (2 * e + k) = x ^ (e + k) := by rw [← zpow_add₀ h1]; ring_nf
  have ey : y ^ (-e) * y ^ (2 * e + k) = y ^ (e + k) := by rw [← zpow_add₀ h2]; ring_nf
  have hn : -(-2 * e - (k : ℤ)) = 2 * e + k := by ring
  simp only [mul_inv, mul_zpow, inv_zpow', ← zpow_neg, hn, ← ed, ← ex, ← ey]
  ring

/-- The product `sym` is analytic at `0` and is `1` there. -/
theorem analyticAt_tail (hq : ‖q‖ < 1) : AnalyticAt ℂ (tail q 0) 0 :=
  (differentiableOn_tail hq 0).analyticAt (ball_mem_nhds 0 one_pos)

theorem analyticAt_sym (hq : ‖q‖ < 1) (t : ℤ) : AnalyticAt ℂ (sym q t) 0 := by
  refine AnalyticAt.mul (AnalyticAt.fun_comp ?_ (analyticAt_const.mul analyticAt_id))
    (AnalyticAt.fun_comp ?_ (analyticAt_const.mul analyticAt_id)) <;>
    simpa using analyticAt_tail hq

theorem analyticAt_multiplier (L : List (ℚ × ℤ)) : AnalyticAt ℂ (multiplier L) 0 := by
  refine Differentiable.analyticAt ?_ 0
  unfold multiplier
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    have : Differentiable ℂ fun ε : ℂ => (L.map fun x => (x.1 : ℂ) *
        (1 - exp ((x.2 : ℂ) * ε))).sum := by simpa using ih.const_add (-1)
    fun_prop

/-- The second derivative of a product. -/
theorem deriv_deriv_mul {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    deriv (deriv fun z => f z * g z) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have h : deriv (fun z => f z * g z) =ᶠ[𝓝 x] fun z => deriv f z * g z + f z * deriv g z := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    exact deriv_fun_mul hfz.differentiableAt hgz.differentiableAt
  rw [h.deriv_eq]
  refine ((hf.deriv.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).add
    (hf.differentiableAt.hasDerivAt.mul hg.deriv.differentiableAt.hasDerivAt)).deriv.trans ?_
  ring

/-- The derivatives of a product of functions with the value `1`. -/
theorem deriv_mul_of_one {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (f0 : f 0 = 1) (g0 : g 0 = 1) :
    deriv (fun z => f z * g z) 0 = deriv f 0 + deriv g 0 ∧
      deriv (deriv fun z => f z * g z) 0 =
        deriv (deriv f) 0 + 2 * deriv f 0 * deriv g 0 + deriv (deriv g) 0 := by
  refine ⟨?_, ?_⟩
  · rw [deriv_fun_mul hf.differentiableAt hg.differentiableAt, f0, g0, one_mul, mul_one]
  · rw [deriv_deriv_mul hf hg, f0, g0, one_mul, mul_one]

/-- The first two derivatives after scaling the argument. -/
theorem deriv_comp_scale (f : ℂ → ℂ) (c : ℂ) :
    deriv (fun z => f (c * z)) 0 = c * deriv f 0 ∧
      deriv (deriv fun z => f (c * z)) 0 = c ^ 2 * deriv (deriv f) 0 := by
  have h : deriv (fun z => f (c * z)) =ᶠ[𝓝 0] fun z => c * deriv f (c * z) :=
    Eventually.of_forall fun z => by simp [deriv_comp_mul_left]
  refine ⟨by simp [deriv_comp_mul_left], ?_⟩
  rw [h.deriv_eq, deriv_const_mul_field]
  simp [deriv_comp_mul_left, pow_two, mul_assoc]

/-- The derivatives of a power at a critical point of value `1`. -/
theorem deriv_zpow_critical {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (h1 : deriv f 0 = 0) (e : ℤ) :
    deriv (fun z => f z ^ e) 0 = 0 ∧
      deriv (deriv fun z => f z ^ e) 0 = e * deriv (deriv f) 0 := by
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne (by simp [h0]))
  have h : deriv (fun z => f z ^ e) =ᶠ[𝓝 0] fun z => e * f z ^ (e - 1) * deriv f z :=
    hne.mono fun z hz =>
      ((hasDerivAt_zpow e (f z) (.inl hz.2)).comp z hz.1.differentiableAt.hasDerivAt).deriv
  refine ⟨by rw [h.eq_of_nhds]; simp [h1], ?_⟩
  rw [h.deriv_eq]
  refine ((((hasDerivAt_zpow (e - 1) (f 0) (.inl (by simp [h0]))).comp 0
    hf.differentiableAt.hasDerivAt).const_mul (e : ℂ)).mul
      hf.deriv.differentiableAt.hasDerivAt).deriv.trans ?_
  simp [h0, h1]

/-- The derivatives of the first quotient at `0`. -/
theorem deriv_tail_zero (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    deriv (tail q 0) 0 = -lambertOne q 0 ∧
      deriv (deriv (tail q 0)) 0 = lambertOne q 0 ^ 2 - lambertTwo q 0 := by
  have h := eventually_hasDerivAt_tail hq hq' 0
  have h1 := h.self_of_nhds
  refine ⟨by rw [h1.deriv, tail_zero hq', tailLogDeriv_zero, one_mul], ?_⟩
  have hd : deriv (tail q 0) =ᶠ[𝓝 0] fun z => tail q 0 z * tailLogDeriv q 0 z :=
    h.mono fun z hz => hz.deriv
  rw [hd.deriv_eq]
  refine (h1.mul (hasDerivAt_tailLogDeriv hq hq' 0)).deriv.trans ?_
  rw [tail_zero hq', tailLogDeriv_zero]
  ring

/-- The derivatives of a power of `sym` at `0`. -/
theorem deriv_sym_zpow (hq : q ≠ 0) (hq' : ‖q‖ < 1) (t e : ℤ) :
    deriv (fun z => sym q t z ^ e) 0 = 0 ∧
      deriv (deriv fun z => sym q t z ^ e) 0 = -2 * (t : ℂ) ^ 2 * e * lambertTwo q 0 := by
  have ha := analyticAt_tail hq'
  obtain ⟨d1, d2⟩ := deriv_tail_zero hq hq'
  obtain ⟨p1, p2⟩ := deriv_comp_scale (tail q 0) (t : ℂ)
  obtain ⟨n1, n2⟩ := deriv_comp_scale (tail q 0) (-(t : ℂ))
  have hap : AnalyticAt ℂ (fun z => tail q 0 ((t : ℂ) * z)) 0 :=
    AnalyticAt.fun_comp (by simpa using ha) (analyticAt_const.mul analyticAt_id)
  have han : AnalyticAt ℂ (fun z => tail q 0 (-(t : ℂ) * z)) 0 :=
    AnalyticAt.fun_comp (by simpa using ha) (analyticAt_const.mul analyticAt_id)
  have e1 : deriv (sym q t) 0 = 0 := by
    refine (deriv_fun_mul hap.differentiableAt han.differentiableAt).trans ?_
    rw [p1, n1, mul_zero, mul_zero, tail_zero hq']
    ring
  have e2 : deriv (deriv (sym q t)) 0 = -2 * (t : ℂ) ^ 2 * lambertTwo q 0 := by
    refine (deriv_deriv_mul hap han).trans ?_
    rw [p1, n1, p2, n2, mul_zero, mul_zero, tail_zero hq', d1, d2]
    ring
  obtain ⟨z1, z2⟩ := deriv_zpow_critical (analyticAt_sym hq' t) (by simp [sym, tail_zero hq']) e1 e
  exact ⟨z1, by rw [z2, e2]; ring⟩

/-- The derivatives of the multiplier at `0`. -/
theorem deriv_multiplier (L : List (ℚ × ℤ)) :
    deriv (multiplier L) 0 = -(L.map fun x => (x.1 : ℂ) * x.2).sum ∧
      deriv (deriv (multiplier L)) 0 = -(L.map fun x => (x.1 : ℂ) * (x.2 : ℂ) ^ 2).sum := by
  have h : ∀ z : ℂ, HasDerivAt (multiplier L)
      (-(L.map fun x => (x.1 : ℂ) * (x.2 : ℂ) * exp ((x.2 : ℂ) * z)).sum) z := fun z => by
    induction L with
    | nil =>
      refine ((hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)).congr_deriv ?_ <;> simp [multiplier]
    | cons x L ih =>
      have hx := ((((hasDerivAt_id z).const_mul (x.2 : ℂ)).cexp.const_sub 1).const_mul
        (x.1 : ℂ)).add ih
      refine (hx.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_deriv ?_
      · simp [multiplier]; ring
      · simp; ring
  refine ⟨by simpa using (h 0).deriv, ?_⟩
  rw [show deriv (multiplier L) = _ from funext fun z => (h z).deriv]
  have h' : HasDerivAt (fun z : ℂ => (L.map fun x =>
      (x.1 : ℂ) * (x.2 : ℂ) * exp ((x.2 : ℂ) * z)).sum)
      (L.map fun x => (x.1 : ℂ) * (x.2 : ℂ) ^ 2).sum 0 := by
    clear h
    induction L with
    | nil => simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
    | cons x L ih =>
      refine ((((hasDerivAt_id (0 : ℂ)).const_mul (x.2 : ℂ)).cexp.const_mul
        ((x.1 : ℂ) * x.2)).add ih).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_) |>.congr_deriv ?_
      · simp
      · simp; ring
  exact h'.neg.deriv

/-- The derivatives of `(e^z - 1) / z` at `0`. -/
theorem deriv_dslope_exp :
    deriv (dslope exp 0) 0 = 1 / 2 ∧ deriv (deriv (dslope exp 0)) 0 = 1 / 3 := by
  have h0 := differentiable_dslope_exp
  have h1 : Differentiable ℂ (deriv (dslope exp 0)) :=
    differentiableOn_univ.1 (h0.differentiableOn.deriv isOpen_univ)
  have h2 : Differentiable ℂ (deriv (deriv (dslope exp 0))) :=
    differentiableOn_univ.1 (h1.differentiableOn.deriv isOpen_univ)
  have e0 : (fun z => z * dslope exp 0 z) = fun z => exp z - 1 := funext fun z => by
    simpa using sub_smul_dslope exp 0 z
  have e1 : (fun z => dslope exp 0 z + z * deriv (dslope exp 0) z) = exp := funext fun z => by
    have := ((hasDerivAt_id z).mul (h0 z).hasDerivAt).deriv
    rw [show (id * dslope exp 0 : ℂ → ℂ) = fun z => exp z - 1 from e0] at this
    simpa [add_comm] using this.symm
  have e2 : (fun z => 2 * deriv (dslope exp 0) z + z * deriv (deriv (dslope exp 0)) z) = exp :=
    funext fun z => by
      have := ((h0 z).hasDerivAt.add ((hasDerivAt_id z).mul (h1 z).hasDerivAt)).deriv
      rw [show (dslope exp 0 + id * deriv (dslope exp 0) : ℂ → ℂ) = exp from e1] at this
      simp at this
      linear_combination -this
  have e3 := (((h1 0).hasDerivAt.const_mul 2).add ((hasDerivAt_id 0).mul (h2 0).hasDerivAt)).deriv
  have e2' := congrFun e2 0
  rw [show ((fun y => 2 * deriv (dslope exp 0) y) + id * deriv (deriv (dslope exp 0)) : ℂ → ℂ) = exp
    from e2] at e3
  simp at e3 e2'
  exact ⟨by linear_combination e2' / 2, by linear_combination -e3 / 3⟩

/-- The derivatives of an exponential at `0`. -/
theorem deriv_exp_mul (c : ℂ) :
    deriv (fun z => exp (c * z)) 0 = c ∧ deriv (deriv fun z => exp (c * z)) 0 = c ^ 2 := by
  have h := deriv_comp_scale exp c
  simpa using h

/-- The outer multiplier and its derivatives at `0`, for `k = 0` and `k = 1`. -/
theorem deriv_outerMultiplier (L : List (ℚ × ℤ)) (t e : ℤ) {k : ℕ} (hk : k ≤ 1) :
    AnalyticAt ℂ (outerMultiplier L t e k) 0 ∧ outerMultiplier L t e k 0 = 1 ∧
      deriv (outerMultiplier L t e k) 0 = deriv (multiplier L) 0 + e * t + k * t / 2 ∧
      deriv (deriv (outerMultiplier L t e k)) 0 = deriv (deriv (multiplier L)) 0 + (e * t) ^ 2 +
        k * t ^ 2 / 3 + 2 * deriv (multiplier L) 0 * (e * t) +
          (deriv (multiplier L) 0 + e * t) * (k * t) := by
  have hM := analyticAt_multiplier L
  have m0 : multiplier L 0 = 1 := by simp [multiplier]
  have hE : AnalyticAt ℂ (fun ε : ℂ => exp (e * t * ε)) 0 :=
    Differentiable.analyticAt (by fun_prop) 0
  have hD : AnalyticAt ℂ (fun ε : ℂ => dslope exp 0 (t * ε) ^ k) 0 := by
    have := differentiable_dslope_exp
    exact Differentiable.analyticAt (by fun_prop) 0
  have hd : deriv (fun ε : ℂ => dslope exp 0 (t * ε) ^ k) 0 = k * t / 2 ∧
      deriv (deriv fun ε : ℂ => dslope exp 0 (t * ε) ^ k) 0 = k * t ^ 2 / 3 := by
    obtain ⟨d1, d2⟩ := deriv_comp_scale (dslope exp 0) t
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp
    · simp only [pow_one, d1, d2, deriv_dslope_exp.1, deriv_dslope_exp.2]
      constructor <;> push_cast <;> ring
  obtain ⟨a1, a2⟩ := deriv_mul_of_one hM hE m0 (by simp)
  obtain ⟨b1, b2⟩ := deriv_mul_of_one (hM.fun_mul hE) hD (by simp [m0]) (by simp)
  obtain ⟨e1, e2⟩ := deriv_exp_mul (e * t)
  rw [show outerMultiplier L t e k = fun ε => multiplier L ε * exp (e * t * ε) *
    dslope exp 0 (t * ε) ^ k from rfl]
  refine ⟨(hM.fun_mul hE).fun_mul hD, by simp [m0], ?_, ?_⟩
  · rw [b1, a1, e1, hd.1]
  · rw [b2, a1, a2, e1, e2, hd.1, hd.2]
    ring

/-- **The first three derivatives** of the deformed series times an analytic function and a power of
`sym`. -/
theorem derivatives_product (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 1) (t e : ℤ) (s : ℂ) (m : ℤ) :
    let F := fun ε => h ε * sym q t ε ^ e * series A B q m (s * ε)
    AnalyticAt ℂ F 0 ∧ iteratedDeriv 0 F 0 = derivative A B q 0 m ∧
      iteratedDeriv 1 F 0 = deriv h 0 * derivative A B q 0 m + s * derivative A B q 1 m ∧
      iteratedDeriv 2 F 0 =
        (deriv (deriv h) 0 - 2 * (t : ℂ) ^ 2 * e * lambertTwo q 0) * derivative A B q 0 m +
          2 * deriv h 0 * s * derivative A B q 1 m + s ^ 2 * derivative A B q 2 m := by
  have hS : AnalyticAt ℂ (series A B q m) 0 :=
    (differentiableOn_series hA hq hq' m).analyticAt (ball_mem_nhds 0 one_pos)
  have hSt : AnalyticAt ℂ (fun z => series A B q m (s * z)) 0 :=
    AnalyticAt.fun_comp (by simpa using hS) (analyticAt_const.mul analyticAt_id)
  have hg := (analyticAt_sym hq' t).fun_zpow (n := e) (by simp [sym, tail_zero hq'])
  obtain ⟨g1, g2⟩ := deriv_sym_zpow hq hq' t e
  obtain ⟨s1, s2⟩ := deriv_comp_scale (series A B q m) s
  have g0 : sym q t 0 ^ e = 1 := by simp [sym, tail_zero hq']
  have hd := deriv_deriv_mul hh hg
  have hd1 : deriv (fun z => h z * sym q t z ^ e) 0 = deriv h 0 := by
    rw [deriv_fun_mul hh.differentiableAt hg.differentiableAt, h0, g0, g1]; ring
  refine ⟨(hh.fun_mul hg).fun_mul hSt, by simp [h0, g0, derivative], ?_, ?_⟩
  · rw [iteratedDeriv_one, deriv_fun_mul (hh.fun_mul hg).differentiableAt hSt.differentiableAt, hd1,
      h0, g0, s1, mul_zero]
    simp [derivative, iteratedDeriv_one]
  · rw [iteratedDeriv_succ', iteratedDeriv_one, deriv_deriv_mul (hh.fun_mul hg) hSt, hd, hd1, h0,
      g0,
      s1, s2, g1, g2, mul_zero]
    simp only [derivative, iteratedDeriv_succ', iteratedDeriv_zero]
    ring_nf

/-- The derivatives of the deformed sums are those of an analytic function equal to the total near
`ε = 0`. -/
theorem hasDerivatives_expansionSums {A A' : ℕ} (hA : 0 < A) (hA' : 0 < A') (hq : q ≠ 0)
    (hq' : ‖q‖ ≠ 1) {t e : ℤ} {L : List (ℚ × ℤ)} {m : ℤ} {r : ℕ} {F : ℂ → ℂ} {c : Fin r → ℂ}
    (hF : AnalyticAt ℂ F 0) (h : total A (A + A') q t e L m =ᶠ[𝓝 0] F)
    (hc : ∀ j : Fin r, c j = iteratedDeriv j F 0) :
    HasDerivatives (expansionSums A (A + A') t e L) q m c :=
  ⟨F, hF, ((eventually_total hA hA' hq hq' t e L m).and h).filter_mono nhdsWithin_le_nhds |>.mono
    fun _ hε => ⟨hε.1.1, hε.1.2.trans hε.2⟩, hc⟩

end FurtherTheory.StateIntegralExpansion
