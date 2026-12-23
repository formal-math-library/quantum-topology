/-
The fundamental system of deformed sums of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.StateIntegralExpansion
import Canon.Lemmas.KnotResurgence.CasoratianBasis
import Canon.Lemmas.KnotResurgence.FigureEightDescendantDeformed

/-!
# The fundamental matrix of the figure-eight knot

The q-series `G⁰` and `G¹` of GGM are the value and the first derivative of a deformed sum.  Inside
the unit circle they are a fundamental system of the equation of the figure-eight knot, and so are
outside their values at the inverse nome.

## Main definitions

* `FurtherTheory.FigureEightMatrix.equation`: the equation.
* `FurtherTheory.FigureEightMatrix.matrix`: the fundamental matrix.

## Main results

* `FurtherTheory.FigureEightMatrix.isFundamentalSystemOfDeformedSums_matrix`: it is a fundamental
  system of deformed sums.
-/

noncomputable section

open Complex Filter LaurentPolynomial QDifference FurtherTheory.StateIntegralExpansion

namespace FurtherTheory.FigureEightMatrix

/-- The equation `y (m+2) - (2 - q x) y (m+1) + y m = 0` of the figure-eight knot. -/
def equation : Fin (2 + 1) → ℤ[T;T⁻¹][T;T⁻¹] :=
  ![1, C (T 1 : ℤ[T;T⁻¹]) * T 1 - 2, 1]

/-- The q-series of the figure-eight knot solves its equation at every nome in the disc. -/
theorem isSolution_gZero (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    IsSolution equation q (FigureEightDescendant.gZero q) := fun m => by
  have h := FigureEightDescendant.recurrence q.ne_zero hq (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring, add_sub_cancel_right, zpow_add_one₀ q.ne_zero] at h
  simp [Fin.sum_univ_three, equation, coefficientAt, map_ofNat]
  linear_combination h

/-- The q-series `G⁰, G¹` of the figure-eight knot. -/
abbrev pair : Fin 2 → ℂ → ℤ → ℂ :=
  ![FigureEightDescendant.gZero, FigureEightDescendant.gOne]

/-- The deformed sums of the figure-eight knot. -/
abbrev sums : List DeformedSum := expansionSums 1 (1 + 1) 2 (-1) [(-1, 1)]

/-- The q-series as derivatives of the deformed series of `F_{1,2}`. -/
theorem pair_eq {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) :
    pair 0 p k = StateIntegralDescendant.derivative 1 2 p 0 k ∧
      pair 1 p k = StateIntegralDescendant.derivative 1 2 p 0 k +
        2 * StateIntegralDescendant.derivative 1 2 p 1 k := by
  have h : FigureEightDescendant.deformedSeries p k = fun ε =>
      StateIntegralDescendant.series 1 2 p k (2 * ε) := funext fun ε => tsum_congr fun n => by
    have e : ε * (2 * (k : ℂ) + 2 * n) = 2 * ε * (k + n) := by ring
    simp [FigureEightDescendant.deformedTerm, StateIntegralDescendant.term,
      FigureEightDescendant.deformedTail, StateIntegralDescendant.tail, add_comm 1, e]
  have h0 := FigureEightDescendant.deformedSeries_zero hp k
  have h1 := FigureEightDescendant.deriv_deformedSeries hp0 hp k
  rw [h] at h0 h1
  rw [(deriv_comp_scale _ 2).1] at h1
  simp only [mul_zero] at h0
  simp only [StateIntegralDescendant.derivative, iteratedDeriv_zero, iteratedDeriv_one, h0, h1]
  simp [pair]

/-- **The derivatives of the deformed sums of the figure-eight knot** are `G⁰, G¹` inside the unit
circle, and outside their values at the inverse nome and `-k`, with the signs `1, -1`. -/
theorem hasDerivatives_pair {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (k : ℤ) :
    (HasDerivatives sums p k fun j => pair j p k) ∧
      HasDerivatives sums p⁻¹ k fun j => (-1) ^ (j : ℕ) * pair j p (-k) := by
  have hp' : 1 < ‖p⁻¹‖ := by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hp0)).2 hp
  obtain ⟨h1, h2⟩ := deriv_multiplier [(-1, 1)]
  refine ⟨?_, ?_⟩
  · obtain ⟨ha, t0, t1, -⟩ := derivatives_product (A := 1) (B := 2) one_pos hp0 hp
      (analyticAt_multiplier [(-1, 1)]) (by simp [multiplier]) 2 (-1) ((2 : ℤ) : ℂ) k
    obtain ⟨e0, e1⟩ := pair_eq hp0 hp k
    refine hasDerivatives_expansionSums (A := 1) (A' := 1) one_pos one_pos hp0 hp.ne ha
      (eventually_total_of_norm_lt hp 2 (-1) _ k) fun j => ?_
    fin_cases j
    · exact e0.trans t0.symm
    · refine e1.trans (Eq.trans ?_ t1.symm)
      rw [h1]
      norm_num
  · obtain ⟨hM, m0, m1, -⟩ := deriv_outerMultiplier [(-1, 1)] 2 (-1) zero_le_one
    obtain ⟨ha, t0, t1, -⟩ := derivatives_product (A := 1) (B := 2) one_pos hp0 hp hM m0 2
      (-1 + (0 : ℕ)) (-((2 : ℤ) : ℂ)) (-k)
    obtain ⟨e0, e1⟩ := pair_eq hp0 hp (-k)
    have ht := eventually_total_of_one_lt (A := 1) (A' := 1) (inv_ne_zero hp0) hp' 2 (-1) 0
      (by norm_num) [(-1, 1)] k
    rw [inv_inv] at ht
    refine hasDerivatives_expansionSums (A := 1) (A' := 1) one_pos one_pos (inv_ne_zero hp0)
      hp'.ne' ha ht fun j => ?_
    fin_cases j
    · exact (by simp [e0] : _ = StateIntegralDescendant.derivative 1 2 p 0 (-k)).trans t0.symm
    · refine Eq.trans ?_ t1.symm
      rw [m1, h1]
      simp only [Fin.mk_one, e1]
      norm_num
      ring

/-- The q-series are a fundamental system in the regime `|q| < 1`. -/
theorem isFundamentalSystem_pair : IsFundamentalSystem equation {q | ‖q‖ < 1} pair := by
  refine ⟨⟨one_ne_zero, one_ne_zero⟩,
    fun p hp => ⟨fun j => ?_, clauses_of_casoratian_ne_zero fun m => ?_⟩⟩
  · fin_cases j
    · exact isSolution_gZero p hp
    · intro m
      have h := FigureEightDescendant.recurrence_gOne p.ne_zero hp (m + 1)
      rw [show m + 1 + 1 = m + 2 by ring, add_sub_cancel_right, zpow_add_one₀ p.ne_zero] at h
      simp [Fin.sum_univ_three, equation, pair, coefficientAt, map_ofNat]
      linear_combination h
  · simpa [Matrix.det_fin_two, pair] using
      (FigureEightDescendant.casoratian p.ne_zero hp m).trans_ne two_ne_zero

/-- Their values at `q⁻¹` and `-m` are a fundamental system in the regime `|q| > 1`. -/
theorem isFundamentalSystem_pair_inv :
    IsFundamentalSystem equation {q | 1 < ‖q‖}
      ![fun q k => FigureEightDescendant.gZero q⁻¹ (-k),
        fun q k => -FigureEightDescendant.gOne q⁻¹ (-k)] := by
  refine ⟨⟨one_ne_zero, one_ne_zero⟩, fun q hq => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p : ℂˣ, p⁻¹ = q := ⟨q⁻¹, inv_inv q⟩
  have hp : ‖(p : ℂ)‖ < 1 := by
    have h : 1 < ‖(p : ℂ)‖⁻¹ := by simpa using hq
    exact (one_lt_inv₀ (norm_pos_iff.mpr p.ne_zero)).mp h
  simp only [Units.val_inv_eq_inv_val]
  refine ⟨fun j m => ?_, clauses_of_casoratian_ne_zero fun m => ?_⟩
  · have h0 := FigureEightDescendant.recurrence p.ne_zero hp (-m + -1)
    have h1 := FigureEightDescendant.recurrence_gOne p.ne_zero hp (-m + -1)
    rw [zpow_add₀ p.ne_zero, zpow_neg, zpow_neg_one] at h0 h1
    rw [show -m + -1 + 1 = -m by ring, show -m + -1 - 1 = -(m + 2) by ring,
      show -m + -1 = -(m + 1) by ring] at h0 h1
    refine (Fin.sum_univ_three _).trans ?_
    fin_cases j <;>
      simp only [equation, coefficientAt, inv_inv, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one,
        Matrix.head_cons, Matrix.tail_cons, map_sub, map_mul, map_one, map_ofNat, eval₂_C,
        eval₂_T, zpow_one, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, inv_zpow',
        zpow_neg, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, add_zero]
    · linear_combination h0
    · linear_combination -h1
  · have h := FigureEightDescendant.casoratian p.ne_zero hp (-(m + 1))
    rw [show -(m + 1) + 1 = -m by ring] at h
    intro h'
    simp [Matrix.det_fin_two] at h'
    rw [show -1 + -m = -(m + 1) by ring] at h'
    exact two_ne_zero (h.symm.trans (by linear_combination h'))

/-- The matrix of the figure-eight knot on both sides of the circle: `G⁰, G¹` inside, and their
values at `q⁻¹` and `-m`, with the signs `1, -1`, outside. -/
def matrix : Fin 2 → ℂ → ℤ → ℂ := fun j q k =>
  if ‖q‖ < 1 then pair j q k else (-1) ^ (j : ℕ) * pair j q⁻¹ (-k)

/-- **The matrix of the figure-eight knot** is a fundamental system of deformed sums. -/
theorem isFundamentalSystemOfDeformedSums_matrix :
    IsFundamentalSystemOfDeformedSums equation sums matrix := by
  have hin : ∀ q : ℂ, ‖q‖ < 1 → ∀ j k, matrix j q k = pair j q k := fun q hq j k => if_pos hq
  have hout : ∀ q : ℂ, 1 < ‖q‖ → ∀ j k, matrix j q k = (-1) ^ (j : ℕ) * pair j q⁻¹ (-k) :=
    fun q hq j k => if_neg (not_lt.2 hq.le)
  refine ⟨fun q hq hq' m => ?_, isFundamentalSystem_pair.1, fun q hq => ?_⟩
  · rcases lt_or_gt_of_ne hq' with hq' | hq'
    · simpa only [hin q hq'] using (hasDerivatives_pair hq hq' m).1
    · simpa only [hout q hq', inv_inv] using
        (hasDerivatives_pair (inv_ne_zero hq) (norm_inv_lt hq') m).2
  · rcases lt_or_gt_of_ne hq with hq | hq
    · simpa only [show ∀ j, matrix j (q : ℂ) = pair j q from
        fun j => funext (hin q hq j)] using isFundamentalSystem_pair.2 q hq
    · have e : (fun j => matrix j (q : ℂ)) = fun j =>
          (![fun q k => FigureEightDescendant.gZero q⁻¹ (-k),
            fun q k => -FigureEightDescendant.gOne q⁻¹ (-k)] : Fin 2 → ℂ → ℤ → ℂ) j q := by
        funext j k
        rw [hout q hq]
        fin_cases j <;> simp [pair]
      have h := isFundamentalSystem_pair_inv.2 q hq
      exact ⟨fun j => by simpa only [congrFun e j] using h.1 j, e ▸ h.2.1, by
        simpa only [fun j k => congrFun (congrFun e j) k] using h.2.2⟩

end FurtherTheory.FigureEightMatrix
