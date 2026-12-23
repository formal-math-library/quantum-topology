import Canon.Lemmas.GopakumarVafa.BarnesExpansion
import Canon.Lemmas.GopakumarVafa.GenusZeroIntegral

/-!
# The closed forms of the genus coefficients of `U(N)` Chern–Simons theory on the three-sphere

At fixed `t = N gₛ` the coefficient of `gₛ ^ (2 g - 2)` in `log Z_N` is, up to a cubic in `t` at
genus zero, a linear term at genus one and the term `log gₛ / 12`, the free energy of the resolved
conifold: a multiple of `Li_{3 - 2 g}(e^{-t})` plus, from genus two on, the constant-map term.

## Main results

* `GopakumarVafa.exists_isBigO_log_partition_closedForm`: the expansion with these coefficients.
-/

noncomputable section

open Real Finset Filter Asymptotics ChernSimons
open scoped Nat

namespace GopakumarVafa

/-- The derivatives of the summed function: Leibniz's rule with the factor `1 - u`. -/
theorem iteratedDeriv_meshFun (t : ℝ) (m : ℕ) (u : ℝ) :
    iteratedDeriv (m + 1) (meshFun t) u =
      (1 - u) * t ^ (m + 1) * iteratedDeriv (m + 1) logSinhc (t * u)
        - (m + 1) * t ^ m * iteratedDeriv m logSinhc (t * u) := by
  have hd : ∀ (k : ℕ) (v : ℝ), HasDerivAt (fun x => iteratedDeriv k logSinhc (t * x))
      (t * iteratedDeriv (k + 1) logSinhc (t * v)) v := fun k v => by
    have hk : HasDerivAt (iteratedDeriv k logSinhc)
        (iteratedDeriv (k + 1) logSinhc (t * v)) (t * v) := by
      rw [iteratedDeriv_succ]
      exact (contDiff_logSinhc.differentiable_iteratedDeriv (n := ((k + 1 : ℕ) : ℕ∞)) k
        (by norm_cast; omega) _).hasDerivAt
    refine (hk.comp v ((hasDerivAt_id v).const_mul t)).congr_deriv ?_
    ring
  induction m generalizing u with
  | zero =>
    have h : HasDerivAt (meshFun t) _ u := ((hasDerivAt_id' u).const_sub 1).mul (hd 0 u)
    rw [iteratedDeriv_one, h.deriv]
    simp
    ring
  | succ m ih =>
    have h : HasDerivAt (fun x : ℝ => (1 - x) * t ^ (m + 1) * iteratedDeriv (m + 1) logSinhc (t * x)
        - (m + 1) * t ^ m * iteratedDeriv m logSinhc (t * x)) _ u :=
      (((((hasDerivAt_id' u).const_sub 1).mul_const (t ^ (m + 1))).mul (hd (m + 1) u)).sub
        ((hd m u).const_mul (((m : ℝ) + 1) * t ^ m)))
    rw [iteratedDeriv_succ, show iteratedDeriv (m + 1) (meshFun t) = _ from funext ih, h.deriv]
    push_cast
    ring

/-- The Euler–Maclaurin coefficients of genus one. -/
theorem meshCoeff_one {t : ℝ} (ht : 0 < t) :
    meshCoeff t 1 = -(1 / 12) * (t / 2 - expSum (-1) t - log t) := by
  have h0 : deriv logSinhc 0 = 0 := by
    simpa [iteratedDeriv_one] using iteratedDeriv_logSinhc_zero_of_odd odd_one
  rw [← logSinhc_eq ht, meshCoeff]
  simp only [meshSeq, show 2 * 1 = 1 + 1 by rfl, iteratedDeriv_meshFun]
  norm_num [bernoulli_two, h0]

/-- The Euler–Maclaurin coefficient of genus `g ≥ 2`: a negative-index polylogarithm, a constant,
and the opposite of the coefficient of Barnes' function. -/
theorem meshCoeff_of_two_le {t : ℝ} (ht : 0 < t) {g : ℕ} (hg : 2 ≤ g) :
    meshCoeff t g = t ^ (2 * g - 2) * ((bernoulli (2 * g) : ℝ) / (2 * g * (2 * g - 2)!)) *
        (expSum (2 * (g : ℤ) - 3) t + (bernoulli (2 * g - 2) : ℝ) / (2 * g - 2 : ℕ))
      - barnesCoeff g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have h1 : 2 * (k + 2) = 2 * k + 3 + 1 := by ring
  have h2 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  have h3 : (2 * ((k + 2 : ℕ) : ℤ) - 3) = ((2 * k : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [meshCoeff, barnesCoeff, h2, h3, h1]
  simp only [meshSeq]
  rw [show 2 * k + 3 = 2 * k + 2 + 1 by rfl, iteratedDeriv_meshFun, iteratedDeriv_meshFun]
  simp only [mul_one, mul_zero]
  rw [iteratedDeriv_logSinhc_zero_of_odd (n := 2 * k + 2 + 1) ⟨k + 1, by ring⟩, mul_zero,
    iteratedDeriv_logSinhc_zero (by omega : 2 ≤ 2 * k + 2), iteratedDeriv_logSinhc (2 * k) ht,
    Even.neg_one_pow (show Even (2 * k) from ⟨k, by ring⟩),
    Odd.neg_one_pow (show Odd (2 * k + 1) from ⟨k, rfl⟩),
    Nat.factorial_succ (2 * k + 2 + 1), Nat.factorial_succ (2 * k + 2),
    Nat.factorial_succ (2 * k + 1)]
  push_cast
  rw [show 2 * ((k : ℝ) + 2) - 2 = 2 * k + 2 by ring]
  field_simp
  ring

/-- The sign of the even Bernoulli numbers. -/
theorem neg_one_pow_mul_abs_bernoulli {k : ℕ} (hk : k ≠ 0) :
    (-1 : ℝ) ^ (k + 1) * |(bernoulli (2 * k) : ℝ)| = bernoulli (2 * k) := by
  have h : 0 ≤ (-1 : ℝ) ^ (k + 1) * (bernoulli (2 * k) : ℝ) := by
    have hs := hasSum_zeta_nat hk
    have h0 := hs.nonneg fun n => by positivity
    have hc : (0 : ℝ) < 2 ^ (2 * k - 1) * π ^ (2 * k) / (2 * k)! := by positivity
    refine (mul_nonneg_iff_of_pos_right hc).1 (h0.trans_eq ?_)
    ring
  rcases Nat.even_or_odd (k + 1) with he | he
  · rw [he.neg_one_pow, one_mul] at h ⊢
    exact abs_of_nonneg h
  · rw [he.neg_one_pow, neg_one_mul] at h ⊢
    rw [abs_of_nonpos (neg_nonneg.1 h), neg_neg]

/-- The asymptotic expansion of `log Z_N (t / N)` at fixed `t` with closed coefficients: at genus
zero `-Li₃(e^{-t})` plus a cubic, at genus one `-log (1 - e^{-t}) / 12` plus a linear term and a
multiple of `log gₛ`, and at genus `g ≥ 2` the multiple-cover and constant-map free energies of
the resolved conifold with the sign `(-1) ^ (g - 1)`. -/
theorem exists_isBigO_log_partition_closedForm :
    ∃ a₀ a₁ a₂ a₃ b₀ b₁ c : ℝ, ∀ t : ℝ, 0 < t → ∀ G : ℕ, 2 ≤ G →
      (fun N : ℕ => log (unitaryThreeSpherePartition N (t / N)) -
        ((t / N) ^ (-2 : ℤ) * (-expSum (-3) t + a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) +
          1 / 12 * expSum (-1) t + b₀ + b₁ * t + c * log (t / N) +
          ∑ g ∈ Icc 2 G, (-1 : ℝ) ^ (g - 1) * (t / N) ^ (2 * g - 2) *
            (|(bernoulli (2 * g) : ℝ)| / (2 * g * (2 * g - 2)!) * expSum (2 * (g : ℤ) - 3) t +
              (-1 : ℝ) ^ g * (|(bernoulli (2 * g) : ℝ)| * |(bernoulli (2 * g - 2) : ℝ)|) /
                (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)!))))
        =O[atTop] fun N : ℕ => (t / N) ^ (2 * G) := by
  obtain ⟨b, hb0, hb, hB⟩ := exists_hasEvenExpansion_barnesRest
  refine ⟨expSum (-3) 0, -(π ^ 2 / 6), 0, 1 / 12, b 1, -(1 / 24), 1 / 12, fun t ht G hG => ?_⟩
  refine ((hasEvenExpansion_logPartition ht hB (hasEvenExpansion_meshSum t) G).congr'
    ?_ .rfl).trans ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < G + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 + 1 < G + 1)]
    have hhigh : ∀ g ∈ Finset.Ico (0 + 1 + 1) (G + 1),
        ((((fun g => if g = 0 then log t / 2 else if g = 1 then -(log t / 12) else 0) : ℕ → ℝ) +
          b + meshCoeff t) g) * (N : ℝ) ^ (2 - 2 * (g : ℤ)) =
        (-1 : ℝ) ^ (g - 1) * (t / N) ^ (2 * g - 2) *
          (|(bernoulli (2 * g) : ℝ)| / (2 * g * (2 * g - 2)!) * expSum (2 * (g : ℤ) - 3) t +
            (-1 : ℝ) ^ g * (|(bernoulli (2 * g) : ℝ)| * |(bernoulli (2 * g - 2) : ℝ)|) /
              (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)!)) := by
      intro g hg
      have hg2 : 2 ≤ g := (Finset.mem_Ico.1 hg).1
      have hp : (N : ℝ) ^ (2 - 2 * (g : ℤ)) = ((N : ℝ) ^ (2 * g - 2))⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg]
        congr 1
        omega
      rw [Pi.add_apply, Pi.add_apply, if_neg (by omega), if_neg (by omega), hb g hg2,
        meshCoeff_of_two_le ht hg2, hp, div_pow, show 2 * g - 2 = 2 * (g - 1) by omega]
      conv_lhs => rw [← neg_one_pow_mul_abs_bernoulli (k := g) (by omega),
        ← neg_one_pow_mul_abs_bernoulli (k := g - 1) (by omega),
        show g - 1 + 1 = g by omega]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ g by omega)
      rw [Nat.add_sub_cancel]
      field_simp
      ring
    rw [show Finset.Icc 2 G = Finset.Ico (0 + 1 + 1) (G + 1) by ext; simp,
      Finset.sum_congr rfl hhigh]
    simp only [Pi.add_apply, if_pos, Nat.zero_add, one_ne_zero, if_false, hb0, meshCoeff_one ht]
    rw [meshCoeff]
    simp [meshSeq, integral_meshFun ht, logSinhcPrim, zpow_neg]
    field_simp
    ring
  · refine IsBigO.of_bound ((t ^ (2 * G))⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [norm_inv, norm_pow, norm_pow, norm_div, Real.norm_of_nonneg ht.le, div_pow,
      inv_mul_eq_div, div_div_cancel_left' (pow_ne_zero _ ht.ne')]

end GopakumarVafa
