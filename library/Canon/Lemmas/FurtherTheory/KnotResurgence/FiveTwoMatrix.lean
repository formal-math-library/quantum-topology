/-
The fundamental system of deformed sums of the knot 5₂.
-/
import Canon.Lemmas.KnotResurgence.CasoratianBasis
import Canon.Lemmas.FurtherTheory.KnotResurgence.FiveTwoDescendant
import Canon.Lemmas.FurtherTheory.KnotResurgence.StateIntegralExpansion

/-!
# The fundamental matrix of the knot `5₂`

The q-series `H⁺ j` and `H⁻ j`, `j = 0, 1, 2`, of the appendix of GGM insert polynomials in
Lambert series into the summands of `F_{2,3}` and `F_{1,3}`.  They are triangular combinations of
the derivatives of the deformed series, so that `H⁺` inside the unit circle and
`(-1)^j H⁻ j (1/q, -m)` outside form a fundamental system of deformed sums for the equation
of `5₂`.

## Main results

* `FurtherTheory.FiveTwoMatrix.isFundamentalSystemOfDeformedSums_matrix`: the fundamental matrix of
  `5₂`.
-/

noncomputable section

open Complex Filter QDifference StateIntegralDescendant FurtherTheory.StateIntegralExpansion

namespace FurtherTheory.FiveTwoMatrix

/-- The summand `(-1)^n q^(n(n+1)/2 + m n) / (q; q)ₙ³`. -/
def minusTerm (q : ℂ) (m : ℤ) (n : ℕ) : ℂ :=
  (-1) ^ n * q ^ ((n : ℤ) * (n + 1) / 2 + m * n) / (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ^ 3

/-- The series `H⁺ j`. -/
def hPlus (j : Fin 3) (q : ℂ) (m : ℤ) : ℂ :=
  let p := fun n : ℕ => 1 + 2 * (n : ℂ) - 3 * lambertOne q n + m
  ∑' n : ℕ, FiveTwoDescendant.term q m n *
    ![1, p n, p n ^ 2 - 1 / 6 - 3 * lambertTwo q n + 4 * lambertTwo q 0] j

/-- The series `H⁻ j`. -/
def hMinus (j : Fin 3) (q : ℂ) (m : ℤ) : ℂ :=
  let p := fun n : ℕ => 1 / 2 + (n : ℂ) - 3 * lambertOne q n + m
  ∑' n : ℕ, minusTerm q m n *
    ![1, p n, p n ^ 2 - 1 / 12 - 3 * lambertTwo q n + 2 * lambertTwo q 0] j

/-- The matrix of `5₂` on both sides of the unit circle. -/
def matrix (j : Fin 3) (q : ℂ) (m : ℤ) : ℂ :=
  if ‖q‖ < 1 then hPlus j q m else (-1) ^ (j : ℕ) * hMinus j q⁻¹ (-m)

variable {q : ℂ}

theorem term_two_three (hq' : ‖q‖ < 1) (m : ℤ) (n : ℕ) :
    StateIntegralDescendant.term 2 3 q m n 0 = FiveTwoDescendant.term q m n := by
  have h : ((2 * (n * (n + 1) / 2) : ℕ) : ℤ) = (n : ℤ) * (n + 1) := by
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]; push_cast; ring
  simp [StateIntegralDescendant.term, FiveTwoDescendant.term, tail_at_zero hq', h, pow_mul,
    div_eq_mul_inv]

theorem term_one_three (hq' : ‖q‖ < 1) (m : ℤ) (n : ℕ) :
    StateIntegralDescendant.term 1 3 q m n 0 = minusTerm q m n := by
  simp [StateIntegralDescendant.term, minusTerm, tail_at_zero hq', div_eq_mul_inv]

/-- A series whose summands insert a combination of the three insertions is that combination of
the derivatives. -/
theorem tsum_eq_derivatives {A B : ℕ} (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ)
    (a b c : ℂ) (f : ℕ → ℂ) (hf : ∀ n, f n = StateIntegralDescendant.term A B q m n 0 *
      (a + b * ((m : ℂ) + A * n - B * lambertOne q n) +
        c * (((m : ℂ) + A * n - B * lambertOne q n) ^ 2 - B * lambertTwo q n))) :
    ∑' n, f n =
      a * derivative A B q 0 m + b * derivative A B q 1 m + c * derivative A B q 2 m := by
  have h0 := hasSum_iteratedDeriv_term (B := B) hA hq hq' m 0
  have h1 := hasSum_iteratedDeriv_term (B := B) hA hq hq' m 1
  have h2 := hasSum_iteratedDeriv_term (B := B) hA hq hq' m 2
  simp only [iteratedDeriv_zero] at h0
  simp only [(iteratedDeriv_term hq hq' m _).1] at h1
  simp only [(iteratedDeriv_term hq hq' m _).2] at h2
  refine ((((h0.mul_left a).add (h1.mul_left b)).add (h2.mul_left c)).congr_fun fun n => ?_).tsum_eq
  rw [hf n]
  ring

/-- `H⁺` by the derivatives of the deformed series of `F_{2,3}`. -/
theorem hPlus_eq (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    hPlus 0 q m = derivative 2 3 q 0 m ∧
    hPlus 1 q m = derivative 2 3 q 0 m + derivative 2 3 q 1 m ∧
    hPlus 2 q m = (5 / 6 + 4 * lambertTwo q 0) * derivative 2 3 q 0 m +
      2 * derivative 2 3 q 1 m + derivative 2 3 q 2 m := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hPlus]
  · rw [tsum_eq_derivatives (A := 2) (B := 3) two_pos hq hq' m 1 0 0 _ fun n => by
      simp [term_two_three hq']]
    ring
  · rw [tsum_eq_derivatives (A := 2) (B := 3) two_pos hq hq' m 1 1 0 _ fun n => by
      rw [term_two_three hq']; simp only [Matrix.cons_val]; push_cast; ring]
    ring
  · rw [tsum_eq_derivatives (A := 2) (B := 3) two_pos hq hq' m (5 / 6 + 4 * lambertTwo q 0) 2 1 _
      fun n => by rw [term_two_three hq']; simp only [Matrix.cons_val]; push_cast; ring]
    ring

/-- `H⁻` by the derivatives of the deformed series of `F_{1,3}`. -/
theorem hMinus_eq (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    hMinus 0 q m = derivative 1 3 q 0 m ∧
    hMinus 1 q m = 1 / 2 * derivative 1 3 q 0 m + derivative 1 3 q 1 m ∧
    hMinus 2 q m = (1 / 6 + 2 * lambertTwo q 0) * derivative 1 3 q 0 m +
      derivative 1 3 q 1 m + derivative 1 3 q 2 m := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hMinus]
  · rw [tsum_eq_derivatives (A := 1) (B := 3) one_pos hq hq' m 1 0 0 _ fun n => by
      simp [term_one_three hq']]
    ring
  · rw [tsum_eq_derivatives (A := 1) (B := 3) one_pos hq hq' m (1 / 2) 1 0 _ fun n => by
      rw [term_one_three hq']; simp only [Matrix.cons_val]; push_cast; ring]
    ring
  · rw [tsum_eq_derivatives (A := 1) (B := 3) one_pos hq hq' m (1 / 6 + 2 * lambertTwo q 0) 1 1 _
      fun n => by rw [term_one_three hq']; simp only [Matrix.cons_val]; push_cast; ring]
    ring

/-- The deformed sums of `5₂`. -/
def sums : List DeformedSum := expansionSums 2 3 1 (-2) [(-7 / 6, 1), (1 / 12, 2)]

/-- Inside the unit circle the derivatives of the sums are the series `H⁺ j`. -/
theorem hasDerivatives_plus (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    HasDerivatives sums q m fun j : Fin 3 => hPlus j q m := by
  obtain ⟨h1, h2⟩ := deriv_multiplier [(-7 / 6, 1), (1 / 12, 2)]
  obtain ⟨ha, t0, t1, t2⟩ := derivatives_product (A := 2) (B := 3) two_pos hq hq'
    (analyticAt_multiplier [(-7 / 6, 1), (1 / 12, 2)]) (by simp [multiplier]) 1 (-2) ((1 : ℤ) : ℂ) m
  obtain ⟨e0, e1, e2⟩ := hPlus_eq hq hq' m
  refine hasDerivatives_expansionSums (A := 2) (A' := 1) two_pos one_pos hq hq'.ne ha
    (eventually_total_of_norm_lt hq' 1 (-2) _ m) fun j => ?_
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact e0.trans t0.symm
  · refine e1.trans (Eq.trans ?_ t1.symm)
    rw [h1]
    norm_num
  · refine e2.trans (Eq.trans ?_ t2.symm)
    rw [h1, h2]
    norm_num

/-- Outside the unit circle they are the series `H⁻ j` at `q⁻¹` and `-m`, with signs `(-1)^j`. -/
theorem hasDerivatives_minus (hq : q ≠ 0) (hq' : 1 < ‖q‖) (m : ℤ) :
    HasDerivatives sums q m fun j : Fin 3 => (-1) ^ (j : ℕ) * hMinus j q⁻¹ (-m) := by
  obtain ⟨h1, h2⟩ := deriv_multiplier [(-7 / 6, 1), (1 / 12, 2)]
  obtain ⟨hM, m0, m1, m2⟩ := deriv_outerMultiplier [(-7 / 6, 1), (1 / 12, 2)] 1 (-2) le_rfl
  obtain ⟨ha, t0, t1, t2⟩ := derivatives_product (A := 1) (B := 3) one_pos (inv_ne_zero hq)
    (norm_inv_lt hq') hM m0 1 (-2 + (1 : ℕ)) (-((1 : ℤ) : ℂ)) (-m)
  obtain ⟨e0, e1, e2⟩ := hMinus_eq (inv_ne_zero hq) (norm_inv_lt hq') (-m)
  refine hasDerivatives_expansionSums (A := 2) (A' := 1) two_pos one_pos hq hq'.ne' ha
    (eventually_total_of_one_lt hq hq' 1 (-2) 1 (by norm_num) _ m) fun j => ?_
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact (by simp [e0] : _ = derivative 1 3 q⁻¹ 0 (-m)).trans t0.symm
  · refine Eq.trans ?_ t1.symm
    rw [e1, m1, h1]
    norm_num
    ring
  · refine Eq.trans ?_ t2.symm
    rw [e2, m1, m2, h1, h2]
    norm_num

/-- A triangular combination with ones on the diagonal keeps three members independent. -/
theorem linearIndependent_triangular {f g : Fin 3 → ℤ → ℂ} (hf : LinearIndependent ℂ f)
    (a b c : ℂ) (h0 : ∀ k, g 0 k = f 0 k) (h1 : ∀ k, g 1 k = a * f 0 k + f 1 k)
    (h2 : ∀ k, g 2 k = b * f 0 k + c * f 1 k + f 2 k) : LinearIndependent ℂ g := by
  refine Fintype.linearIndependent_iff.2 fun x hx => ?_
  have h := Fintype.linearIndependent_iff.1 hf ![x 0 + a * x 1 + b * x 2, x 1 + c * x 2, x 2]
    (funext fun k => by
      have := congrFun hx k
      simp [Fin.sum_univ_three, h0, h1, h2] at this ⊢
      linear_combination this)
  have e0 := h 0
  have e1 := h 1
  have e2 : x 2 = 0 := by simpa using h 2
  simp [e2] at e0 e1
  simp [e1] at e0
  intro i
  fin_cases i <;> assumption

/-- The derivatives are independent. -/
theorem linearIndependent_derivative {A B : ℕ} (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    LinearIndependent ℂ fun (j : Fin B) => derivative A B q j :=
  let ⟨_, hm⟩ := (eventually_casoratian_ne_zero hA hq hq').exists
  linearIndependent_of_casoratian_ne_zero hm

/-- No outer coefficient of the equation vanishes. -/
theorem regular (p : ℂˣ) (n : ℤ) :
    coefficientAt p (p ^ n) (FiveTwoDescendant.equation 0) ≠ 0 ∧
      coefficientAt p (p ^ n) (FiveTwoDescendant.equation (Fin.last 3)) ≠ 0 := by
  refine ⟨?_, ?_⟩ <;> simp [FiveTwoDescendant.equation, coefficientAt, Fin.last]

/-- The outer coefficients are not zero. -/
theorem outer : FiveTwoDescendant.equation 0 ≠ 0 ∧ FiveTwoDescendant.equation (Fin.last 3) ≠ 0 := by
  refine ⟨?_, ?_⟩ <;> simp [FiveTwoDescendant.equation, Fin.last]

/-- A solution of the equation at a nome, written out. -/
theorem isSolution_of (p : ℂˣ) (y : ℤ → ℂ)
    (h : ∀ m : ℤ, y m - 3 * y (m + 1) + (3 - (p : ℂ) ^ (m + 2)) * y (m + 2) - y (m + 3) = 0) :
    IsSolution FiveTwoDescendant.equation p y := fun m => by
  have := h m
  rw [zpow_add₀ p.ne_zero, zpow_ofNat] at this
  simp [FiveTwoDescendant.equation, coefficientAt, Fin.sum_univ_four, map_ofNat]
  linear_combination this

/-- The clauses of a fundamental system from independent solutions. -/
theorem clauses (p : ℂˣ) {f : Fin 3 → ℤ → ℂ}
    (hsol : ∀ j, IsSolution FiveTwoDescendant.equation p (f j)) (hli : LinearIndependent ℂ f) :
    (∀ j, IsSolution FiveTwoDescendant.equation p (f j)) ∧
      LinearIndependent ℂ f ∧ ∀ y : ℤ → ℂ, IsSolution FiveTwoDescendant.equation p y → ∀ m : ℤ,
        ∃ c : Fin 3 → ℂ, ∀ i : Fin 3, y (m + i) = ∑ j, c j * f j (m + i) :=
  ⟨hsol, clauses_of_casoratian_ne_zero
    (casoratian_ne_zero_of_linearIndependent hsol hli (regular p))⟩

/-- The derivatives inside solve the equation. -/
theorem recurrence_plus (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) {j : ℕ} (hj : j < 3) :
    derivative 2 3 q j m - 3 * derivative 2 3 q j (m + 1) +
      (3 - q ^ (m + 2)) * derivative 2 3 q j (m + 2) - derivative 2 3 q j (m + 3) = 0 := by
  have h := recurrence_derivative (A := 2) (B := 3) two_pos hq hq' m hj
  simp [Finset.sum_range_succ, Nat.choose] at h
  linear_combination h

/-- The reflected derivatives outside solve the equation. -/
theorem recurrence_minus (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) {j : ℕ} (hj : j < 3) :
    derivative 1 3 q j (-m) - 3 * derivative 1 3 q j (-(m + 1)) +
      (3 - q ^ (-(m + 2))) * derivative 1 3 q j (-(m + 2)) -
        derivative 1 3 q j (-(m + 3)) = 0 := by
  have h := recurrence_derivative (A := 1) (B := 3) one_pos hq hq' (-(m + 3)) hj
  simp [Finset.sum_range_succ, Nat.choose, -neg_add_rev] at h
  rw [show -(m + 3) + 1 = -(m + 2) by ring, show -(m + 3) + 2 = -(m + 1) by ring,
    show -(m + 3) + 3 = -m by ring] at h
  linear_combination -h

/-- **The matrix of `5₂`** is a fundamental system of deformed sums. -/
theorem isFundamentalSystemOfDeformedSums_matrix :
    IsFundamentalSystemOfDeformedSums FiveTwoDescendant.equation sums matrix := by
  have hin : ∀ p : ℂ, ‖p‖ < 1 → ∀ j k, matrix j p k = hPlus j p k := fun p hp j k => if_pos hp
  have hout : ∀ p : ℂ, 1 < ‖p‖ → ∀ j k, matrix j p k = (-1) ^ (j : ℕ) * hMinus j p⁻¹ (-k) :=
    fun p hp j k => if_neg (not_lt.2 hp.le)
  refine ⟨fun q hq hq' m => ?_, outer, fun p hp => ?_⟩
  · rcases lt_or_gt_of_ne hq' with hq' | hq'
    · simpa only [hin q hq'] using hasDerivatives_plus hq hq' m
    · simpa only [hout q hq'] using hasDerivatives_minus hq hq' m
  rcases lt_or_gt_of_ne hp with hp | hp
  · have e := fun k => hPlus_eq p.ne_zero hp k
    refine clauses p (fun j => isSolution_of p _ fun m => ?_) ?_
    · simp only [hin _ hp]
      have r0 := recurrence_plus p.ne_zero hp m (j := 0) (by norm_num)
      have r1 := recurrence_plus p.ne_zero hp m (j := 1) (by norm_num)
      have r2 := recurrence_plus p.ne_zero hp m (j := 2) (by norm_num)
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, (e _).1, (e _).2.1, (e _).2.2]
      · linear_combination r0
      · linear_combination r0 + r1
      · linear_combination (5 / 6 + 4 * lambertTwo (p : ℂ) 0) * r0 + 2 * r1 + r2
    · refine linearIndependent_triangular
        (linearIndependent_derivative (A := 2) two_pos p.ne_zero hp) 1
        (5 / 6 + 4 * lambertTwo (p : ℂ) 0) 2 (fun k => ?_) (fun k => ?_) fun k => ?_ <;>
        simp [hin _ hp, e]
  · have hp1 := norm_inv_lt hp
    have hp0 : (p : ℂ)⁻¹ ≠ 0 := inv_ne_zero p.ne_zero
    have e := fun k => hMinus_eq hp0 hp1 k
    refine clauses p (fun j => isSolution_of p _ fun m => ?_) ?_
    · simp only [hout _ hp]
      have hpow : (p : ℂ) ^ (m + 2) = (p : ℂ)⁻¹ ^ (-(m + 2)) := by rw [inv_zpow', neg_neg]
      rw [hpow]
      have r0 := recurrence_minus hp0 hp1 m (j := 0) (by norm_num)
      have r1 := recurrence_minus hp0 hp1 m (j := 1) (by norm_num)
      have r2 := recurrence_minus hp0 hp1 m (j := 2) (by norm_num)
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, (e _).1, (e _).2.1,
          (e _).2.2]
      · linear_combination r0
      · linear_combination -(1 / 2) * r0 - r1
      · linear_combination (1 / 6 + 2 * lambertTwo (p : ℂ)⁻¹ 0) * r0 + r1 + r2
    · have hli : LinearIndependent ℂ fun (j : Fin 3) (k : ℤ) =>
          ![1, -1, 1] j * derivative 1 3 (p : ℂ)⁻¹ j (-k) := by
        refine Fintype.linearIndependent_iff.2 fun x hx i => ?_
        have h := Fintype.linearIndependent_iff.1
          (linearIndependent_derivative (A := 1) one_pos hp0 hp1) (fun j => ![1, -1, 1] j * x j)
          (funext fun k => by
            have := congrFun hx (-k)
            simp [Fin.sum_univ_three] at this ⊢
            linear_combination this) i
        fin_cases i <;> simpa using h
      refine linearIndependent_triangular hli (-(1 / 2))
        (1 / 6 + 2 * lambertTwo (p : ℂ)⁻¹ 0) (-1) (fun k => ?_) (fun k => ?_) fun k => ?_ <;>
        simp [hout _ hp, e] <;> ring

end FurtherTheory.FiveTwoMatrix

end
