import Canon.Lemmas.Analysis.EulerMaclaurin
import Canon.Lemmas.GopakumarVafa.ThreeSphere
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The expansion of the smooth part of `log Z_N` by the Euler–Maclaurin formula
-/

namespace GopakumarVafa

open Real Finset Filter Asymptotics MeasureTheory
open scoped Nat ContDiff

/-- The function summed over the mesh `j / N` in the smooth part of `log Z_N (t / N)`. -/
noncomputable def meshFun (t u : ℝ) : ℝ := (1 - u) * logSinhc (t * u)

theorem contDiff_meshFun (t : ℝ) {n : ℕ∞} : ContDiff ℝ n (meshFun t) :=
  (contDiff_const.sub contDiff_id).mul (contDiff_logSinhc.comp (contDiff_const.mul contDiff_id))

@[simp] theorem meshFun_zero (t : ℝ) : meshFun t 0 = 0 := by simp [meshFun]

@[simp] theorem meshFun_one (t : ℝ) : meshFun t 1 = 0 := by simp [meshFun]

/-- The primitive from `0` of `meshFun t`, followed by its iterated derivatives. -/
noncomputable def meshSeq (t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun u => ∫ x in (0 : ℝ)..u, meshFun t x
  | i + 1 => iteratedDeriv i (meshFun t)

theorem hasDerivAt_meshSeq (t : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (meshSeq t i) (meshSeq t (i + 1) x) x := by
  cases i with
  | zero =>
    have hc : Continuous (meshFun t) := (contDiff_meshFun t (n := 0)).continuous
    simpa [meshSeq] using hc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  | succ i =>
    have hd : Differentiable ℝ (iteratedDeriv i (meshFun t)) :=
      (contDiff_meshFun t (n := (i + 1 : ℕ))).differentiable_iteratedDeriv i (by norm_cast; omega)
    simpa [meshSeq, iteratedDeriv_succ] using (hd x).hasDerivAt

/-- The coefficient of `N ^ (2 - 2 g)` in the smooth part of `log Z_N (t / N)`. -/
noncomputable def meshCoeff (t : ℝ) (g : ℕ) : ℝ :=
  (bernoulli (2 * g) : ℝ) / (2 * g)! * (meshSeq t (2 * g) 1 - meshSeq t (2 * g) 0)

theorem sum_range_two_mul_add_one_of_odd {a : ℕ → ℝ} (ha : ∀ g, a (2 * g + 1) = 0) (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), a i = ∑ g ∈ range (n + 1), a (2 * g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, ha,
      sum_range_succ _ (n + 1)]
    ring_nf

/-- The Euler–Maclaurin expansion of the smooth part of `log Z_N (t / N)`. -/
theorem hasEvenExpansion_meshSum (t : ℝ) : HasEvenExpansion (meshSum t) (meshCoeff t) := by
  intro G
  obtain ⟨M, _, hM⟩ := EulerMaclaurin.exists_abs_mul_sum_sub_le (m := 2 * (G + 1)) (by omega)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) (f := meshSeq t (2 * (G + 1) + 1))
    fun x _ => (hasDerivAt_meshSeq t _ x).continuousAt.continuousWithinAt
  have main : (fun N : ℕ => meshSum t N -
      ∑ g ∈ range (G + 1 + 1), meshCoeff t g * (N : ℝ) ^ (2 - 2 * (g : ℤ)))
      =O[atTop] fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹ := by
    refine IsBigO.of_bound (M * K) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hend : (0 : ℝ) + N * (1 / (N : ℝ)) = 1 := by field_simp; ring
    have hmem : ∀ x ∈ Set.Icc (0 : ℝ) (0 + N * (1 / N)), x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => by
      rwa [hend] at hx
    have h := hM (meshSeq t) 0 (1 / N) K N (by positivity)
      (fun i _ x _ => hasDerivAt_meshSeq t i x)
      fun x hx => hK x (hmem x hx)
    rw [hend] at h
    have hsum : meshSum t N =
        (N : ℝ) ^ 2 * (1 / N * ∑ j ∈ range N, meshSeq t 1 (0 + j * (1 / N))) := by
      rw [meshSum, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [meshSeq, iteratedDeriv_zero, meshFun, zero_add]
      rw [show t * ((j : ℝ) * (1 / N)) = j * (t / N) by ring]
      field_simp
    have hmain : ∑ g ∈ range (G + 1 + 1), meshCoeff t g * (N : ℝ) ^ (2 - 2 * (g : ℤ)) =
        (N : ℝ) ^ 2 * (EulerMaclaurin.mainTerm (meshSeq t) (1 / N) (2 * (G + 1)) 1 -
          EulerMaclaurin.mainTerm (meshSeq t) (1 / N) (2 * (G + 1)) 0) := by
      rw [EulerMaclaurin.mainTerm, EulerMaclaurin.mainTerm, ← sum_sub_distrib,
        sum_range_two_mul_add_one_of_odd ?_ (G + 1), mul_sum]
      · refine sum_congr rfl fun g _ => ?_
        have hpow : (N : ℝ) ^ (2 - 2 * (g : ℤ)) = (N : ℝ) ^ 2 * (1 / N) ^ (2 * g) := by
          rw [zpow_sub₀ hN0.ne', one_div, inv_pow, div_eq_mul_inv, ← zpow_natCast,
            ← zpow_natCast]
          norm_num
        rw [meshCoeff, hpow]
        ring
      · intro g
        rcases eq_or_ne g 0 with rfl | hg
        · simp [meshSeq]
        · simp [bernoulli_eq_zero_of_odd (odd_two_mul_add_one g) (by omega)]
    rw [hmain, hsum, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    rw [one_div, inv_pow, show 2 * (G + 1) + 1 = 2 * G + 3 by ring, pow_add]
    field_simp
  refine (main.add ((zpow_succ_isBigO G).const_mul_left (meshCoeff t (G + 1)))).congr_left
    fun N => ?_
  rw [sum_range_succ _ (G + 1)]
  ring

end GopakumarVafa
