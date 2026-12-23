/-
The fundamental matrices of the q-difference equation of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightSeriesValue
import Canon.Lemmas.StatementNotions.StateIntegral.LaurentCoefficients
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The fundamental matrices of the figure-eight knot

The matrix `Wₘ(q)` of Garoufalidis, Gu and Mariño for the figure-eight knot has determinant `2`.
For two integers `m` and `l` the matrices `Wₘ(q)` and `Wₗ(q)` differ by a matrix of integral Laurent
polynomials on the left.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.det_fundamentalMatrix`: the determinant.
* `FurtherTheorems.StateIntegral.FigureEight.exists_fundamentalMatrix_eq_mul`: the values at other
  integers.
* `FurtherTheorems.StateIntegral.FigureEight.hasSum_series_inv`: the values at `q⁻¹`.
-/

noncomputable section

open HahnSeries

open scoped Matrix

namespace FurtherTheorems.StateIntegral.FigureEight

open FigureEightDescendant (gZero gOne casoratian term term_succ bracket eisensteinOne)

/-- A power series whose Laurent series converges at `q` converges there. -/
theorem convergesAt_of_hasSum {q v : ℂ} {f : PowerSeries ℂ} {x : LaurentSeries ℂ}
    (hf : ofPowerSeries ℤ ℂ f = x) (h : HasSum (fun n : ℤ => x.coeff n * q ^ n) v) :
    ConvergesAt q f v (∑' n, ‖PowerSeries.coeff n f * q ^ n‖) := by
  subst hf
  refine ⟨?_, le_rfl⟩
  have := (Nat.cast_injective (R := ℤ)).hasSum_iff (f := fun n : ℤ =>
    (ofPowerSeries ℤ ℂ f).coeff n * q ^ n) (a := v) fun n hn => ?_
  · refine (this.2 h).congr_fun fun n => ?_
    simp [PowerSeries.coeff_coe]
  · rw [PowerSeries.coeff_coe, if_pos, zero_mul]
    by_contra! h0
    exact hn ⟨n.toNat, Int.toNat_of_nonneg h0⟩

/-- The matrix `W₋₁(q)` of power series has determinant `2`. -/
theorem det_eq_two {s : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)}
    (hs : s.map (ofPowerSeries ℤ ℂ) = fundamentalMatrix (-1)) : s.det = 2 := by
  have he (i j : Fin 2) : ofPowerSeries ℤ ℂ (s i j) = fundamentalMatrix (-1) i j := by
    rw [← hs]
    rfl
  refine sub_eq_zero.1 (PowerSeries.ext fun n => congrFun
    (StatementNotions.StateIntegral.eq_zero_of_hasSum_zero
      (a := fun n => PowerSeries.coeff n (s.det - 2)) fun q hq hq' => ?_) n)
  have h₁ := convergesAt_of_hasSum (he 0 0) (hasSum_seriesZero hq hq' _)
  have h₂ := convergesAt_of_hasSum (he 0 1) (hasSum_seriesOne hq hq' _)
  have h₃ := convergesAt_of_hasSum (he 1 0) (hasSum_seriesZero hq hq' _)
  have h₄ := convergesAt_of_hasSum (he 1 1) (hasSum_seriesOne hq hq' _)
  have := (((h₁.mul h₄).add ((convergesAt_C q (-1)).mul (h₂.mul h₃))).add
    (convergesAt_C q (-2))).hasSum
  convert this using 1
  · ext n
    congr 2
    rw [Matrix.det_fin_two, map_neg, map_neg, map_one, map_ofNat]
    ring
  · linear_combination -casoratian hq hq' (-1)

/-- The q-difference equation in terms of the matrices `Wₘ(q)`. -/
theorem fundamentalMatrix_add_one (m : ℤ) : fundamentalMatrix (m + 1) =
    !![0, 1; -1, 2 - single (m + 1) 1] * fundamentalMatrix m := by
  have h₀ := seriesZero_recursion (m + 1)
  have h₁ := seriesOne_recursion (m + 1)
  rw [add_sub_cancel_right] at h₀ h₁
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [fundamentalMatrix, Matrix.mul_apply]
  · linear_combination h₀
  · linear_combination h₁

/-- **The determinant of the matrices `Wₘ(q)`** is `2`. -/
theorem det_fundamentalMatrix (m : ℤ) : (fundamentalMatrix m).det = 2 := by
  have h : Function.Periodic (fun m => (fundamentalMatrix m).det) (1 : ℤ) := fun m => by
    simp only [fundamentalMatrix_add_one, Matrix.det_mul, Matrix.det_fin_two_of]
    ring
  obtain ⟨s, hs, -⟩ := exists_map_eq_fundamentalMatrix
  have h₁ : (fundamentalMatrix (-1)).det = 2 := by
    rw [← hs, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_two hs, map_ofNat]
  rw [← h₁]
  simpa using h.int_mul (m + 1) (-1)

/-- The matrices `Wₘ(q)` are invertible. -/
theorem isUnit_fundamentalMatrix (m : ℤ) : IsUnit (fundamentalMatrix m) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fundamentalMatrix,
    ← map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
  exact (two_ne_zero' ℂ).isUnit.map _

/-- The matrices `Wₘ(q⁻¹)` are invertible. -/
theorem isUnit_fundamentalMatrix_inv (m : ℤ) : IsUnit (!![seriesZero (-m), -seriesOne (-m);
    seriesZero (-m - 1), -seriesOne (-m - 1)] : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) := by
  have h := isUnit_fundamentalMatrix (-m - 1)
  rw [Matrix.isUnit_iff_isUnit_det, fundamentalMatrix, Matrix.det_fin_two_of, sub_add_cancel] at h
  rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of,
    show ∀ a b c d : LaurentSeries ℂ, a * -b - -c * d = d * c - b * a by intros; ring]

/-- For `m ≥ -1` the entries of `Wₘ(q)` have no terms of negative degree. -/
theorem coeff_fundamentalMatrix {m g : ℤ} (hm : -1 ≤ m) (hg : g < 0) (i j : Fin 2) :
    (fundamentalMatrix m i j).coeff g = 0 := by
  have h {f : PowerSeries ℂ} {x : LaurentSeries ℂ} (e : ofPowerSeries ℤ ℂ f = x) :
      x.coeff g = 0 := by
    rw [← e, PowerSeries.coeff_coe, if_pos hg]
  fin_cases i <;> fin_cases j
  exacts [h (exists_ofPowerSeries_eq_hsum hm _).choose_spec.1,
    h (exists_ofPowerSeries_eq_hsum hm _).choose_spec.1,
    h (exists_ofPowerSeries_eq_hsum (by lia) _).choose_spec.1,
    h (exists_ofPowerSeries_eq_hsum (by lia) _).choose_spec.1]

/-- At `m = -2` the series `G¹` has a pole. -/
theorem coeff_seriesOne_neg_two : (seriesOne (-2)).coeff (-1) = 2 := by
  obtain ⟨s, hs, hs₀⟩ := exists_map_eq_fundamentalMatrix
  have h₁ : (seriesOne (-1)).coeff 0 = -2 := by
    have h := congrFun (congrFun hs 0) 1
    have h' := congrFun (congrFun hs₀ 0) 1
    change _ = seriesOne (-1) at h
    rw [← h, Matrix.map_apply, PowerSeries.coeff_coe]
    simpa using h'
  have h₂ : (seriesOne (-1)).coeff (-1) = 0 := coeff_fundamentalMatrix le_rfl (by simp) 0 1
  have h₃ : (seriesOne 0).coeff (-1) = 0 := coeff_fundamentalMatrix le_rfl (by simp) 1 1
  have h := congrArg (coeff · (-1)) (seriesOne_recursion (-1))
  norm_num [sub_mul, two_mul, coeff_single_mul, h₁, h₂, h₃] at h
  linear_combination h

/-- **The matrices at other integers** differ by matrices of determinant `1` whose entries are
integral Laurent polynomials in `q`. -/
theorem exists_fundamentalMatrix_eq_mul (m l : ℤ) :
    ∃ A : Matrix (Fin 2) (Fin 2)
        (Algebra.adjoin ℤ {(single 1 1 : LaurentSeries ℂ), single (-1) 1}),
      A.det = 1 ∧ fundamentalMatrix l = A.map Subtype.val * fundamentalMatrix m := by
  set R := Algebra.adjoin ℤ {(single 1 1 : LaurentSeries ℂ), single (-1) 1}
  have hq (k : ℤ) : (single k 1 : LaurentSeries ℂ) ∈ R := by
    induction k with
    | zero => exact one_mem R
    | succ n h =>
      rw [← one_mul (1 : ℂ), ← single_mul_single]
      exact mul_mem h (Algebra.subset_adjoin (by simp))
    | pred n h =>
      rw [← one_mul (1 : ℂ), sub_eq_add_neg, ← single_mul_single]
      exact mul_mem h (Algebra.subset_adjoin (by simp))
  have step (k : ℤ) : ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det = 1 ∧ fundamentalMatrix (k + 1) = A.map Subtype.val * fundamentalMatrix k := by
    refine ⟨!![0, 1; -1, 2 - ⟨_, hq (k + 1)⟩], by rw [Matrix.det_fin_two_of]; ring, ?_⟩
    rw [fundamentalMatrix_add_one]
    congr 1
    ext1 i j
    fin_cases i <;> fin_cases j <;> rfl
  have hmul (A B : Matrix (Fin 2) (Fin 2) R) :
      (A * B).map Subtype.val = A.map Subtype.val * B.map Subtype.val :=
    Matrix.map_mul (f := R.val)
  induction l using Int.inductionOn' (b := m) with
  | zero => exact ⟨1, Matrix.det_one, by simp⟩
  | succ k _ h =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨B, hB, e'⟩ := step k
    exact ⟨B * A, by simp [hA, hB], by rw [hmul, Matrix.mul_assoc, ← e, e']⟩
  | pred k _ h =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨B, hB, e'⟩ := step (k - 1)
    rw [sub_add_cancel] at e'
    refine ⟨B.adjugate * A, by simp [Matrix.det_adjugate, hA, hB], ?_⟩
    rw [hmul, Matrix.mul_assoc, ← e, e', ← Matrix.mul_assoc, ← hmul, Matrix.adjugate_mul, hB]
    simp

/-- **The orthogonality relations** of the matrices `Wₘ(q)`: the products `Wₘ(q) J Wₗ(q)ᵀ / 2` with
`J = (0 1; -1 0)` have determinant `1` and integral Laurent polynomials in `q` as entries, and they
are `J` for `l = m`. -/
theorem exists_mul_transpose_eq (m l : ℤ) :
    ∃ A : Matrix (Fin 2) (Fin 2)
        (Algebra.adjoin ℤ {(single 1 1 : LaurentSeries ℂ), single (-1) 1}),
      fundamentalMatrix m * !![0, 1 / 2; -1 / 2, 0] * (fundamentalMatrix l)ᵀ = A.map Subtype.val ∧
        A.det = 1 ∧ (l = m → A = !![0, 1; -1, 0]) := by
  have : CharZero (LaurentSeries ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  have h (m : ℤ) : fundamentalMatrix m * !![0, 1 / 2; -1 / 2, 0] * (fundamentalMatrix m)ᵀ =
      !![0, 1; -1, 0] := by
    have hd := det_fundamentalMatrix m
    rw [Matrix.det_fin_two] at hd
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination hd / 2
    · linear_combination -hd / 2
    · ring
  rcases eq_or_ne l m with rfl | hne
  · refine ⟨!![0, 1; -1, 0], ?_, by rw [Matrix.det_fin_two_of]; ring, fun _ => rfl⟩
    rw [h]
    ext1 i j
    fin_cases i <;> fin_cases j <;> rfl
  · obtain ⟨A, hA, e⟩ := exists_fundamentalMatrix_eq_mul m l
    refine ⟨!![0, 1; -1, 0] * Aᵀ, ?_, ?_, fun e => (hne e).elim⟩
    · rw [e, Matrix.transpose_mul, ← Matrix.mul_assoc, h]
      refine Eq.trans ?_ (Matrix.map_mul (f := Subalgebra.val _)).symm
      congr 1
      ext1 i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [Matrix.det_mul, Matrix.det_transpose, hA, Matrix.det_fin_two_of]
      ring

/-- The terms of `G⁰` at `q⁻¹`. -/
theorem term_inv {q : ℂ} (hq : q ≠ 0) (m : ℤ) (n : ℕ) : term q⁻¹ m n = term q (-m) n := by
  induction n with
  | zero => simp [term]
  | succ n h =>
    have e : 1 - q⁻¹ ^ (n + 1) = -(1 - q ^ (n + 1)) * (q ^ (n + 1))⁻¹ := by
      rw [inv_pow]
      field_simp
      ring
    rw [term_succ (inv_ne_zero hq), term_succ hq, h, e, mul_pow, neg_sq, inv_pow,
      div_mul_eq_div_div, div_inv_eq_mul]
    congr 1
    rw [div_mul_eq_mul_div]
    congr 1
    rw [neg_mul, inv_zpow', ← pow_mul, ← zpow_natCast, ← zpow_add₀ hq]
    push_cast
    ring_nf

/-- **The series at `q⁻¹`**: the series `G⁰` and `-G¹` at `-m` converge for `0 < |q| < 1` to the
series of Garoufalidis, Gu and Mariño for `m` at `q⁻¹`, where `E₁(q⁻¹) = -E₁(q)`. -/
theorem hasSum_series_inv {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    HasSum (fun k : ℤ => (seriesZero (-m)).coeff k * q ^ k) (∑' n, term q⁻¹ m n) ∧
      HasSum (fun k : ℤ => (-seriesOne (-m)).coeff k * q ^ k)
        (∑' n, term q⁻¹ m n * (2 * m - eisensteinOne q +
          2 * ∑ j ∈ Finset.range n, (1 + q⁻¹ ^ (j + 1)) / (1 - q⁻¹ ^ (j + 1)))) := by
  have e (j : ℕ) : (1 + q⁻¹ ^ (j + 1)) / (1 - q⁻¹ ^ (j + 1)) =
      -((1 + q ^ (j + 1)) / (1 - q ^ (j + 1))) := by
    have h := FigureEightDescendant.one_sub_pow_ne_zero hq' j
    have h' : q ^ (j + 1) - 1 ≠ 0 := fun h0 => h (by linear_combination -h0)
    rw [inv_pow]
    field_simp
    ring
  have e' : ∑' n, term q (-m) n * (2 * m - eisensteinOne q + 2 * ∑ j ∈ Finset.range n,
      (1 + q⁻¹ ^ (j + 1)) / (1 - q⁻¹ ^ (j + 1))) = -gOne q (-m) := by
    rw [gOne, ← tsum_neg]
    refine tsum_congr fun n => ?_
    simp only [e, Finset.sum_neg_distrib, bracket]
    push_cast
    ring
  simp only [term_inv hq, e', coeff_neg, neg_mul]
  exact ⟨hasSum_seriesZero hq hq' _, (hasSum_seriesOne hq hq' _).neg⟩

end FurtherTheorems.StateIntegral.FigureEight

end
