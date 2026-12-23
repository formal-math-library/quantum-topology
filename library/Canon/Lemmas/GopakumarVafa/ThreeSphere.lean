import Canon.ChernSimons.ThreeSphere
import Canon.Lemmas.GopakumarVafa.GenusSeries
import Canon.Lemmas.GopakumarVafa.LogProduct

/-!
# Elementary facts on the partition function of the three-sphere
-/

namespace GopakumarVafa

open Real Finset ChernSimons Filter Asymptotics

theorem Icc_one_sub_one (N : ℕ) : Icc 1 (N - 1) = Ico 1 N := by
  ext j; simp only [mem_Icc, mem_Ico]; omega

/-- At positive coupling the continuation is the real product. -/
theorem continuation_ofReal (N : ℕ) {g : ℝ} (hg : 0 < g) :
    unitaryThreeSphereContinuation N g =
      (((g / (2 * π)) ^ ((N : ℝ) / 2) *
        ∏ j ∈ Ico 1 N, (2 * sinh ((j : ℝ) * g / 2)) ^ (N - j) : ℝ) : ℂ) := by
  rw [unitaryThreeSphereContinuation, Icc_one_sub_one]
  push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ g / (2 * π) by positivity)]
  rfl

theorem partition_eq (N : ℕ) {g : ℝ} (hg : 0 < g) :
    unitaryThreeSpherePartition N g = (g / (2 * π)) ^ ((N : ℝ) / 2) *
        ∏ j ∈ Ico 1 N, (2 * sinh ((j : ℝ) * g / 2)) ^ (N - j) := by
  rw [unitaryThreeSpherePartition, continuation_ofReal N hg, Complex.ofReal_re]

/-- The partition function is positive and real at positive coupling. -/
theorem partition_pos_and_real (N : ℕ) {g : ℝ} (hg : 0 < g) :
    0 < unitaryThreeSpherePartition N g ∧
      (unitaryThreeSpherePartition N g : ℂ) = unitaryThreeSphereContinuation N g := by
  refine ⟨?_, by rw [partition_eq N hg, continuation_ofReal N hg]⟩
  rw [partition_eq N hg]
  refine mul_pos (rpow_pos_of_pos (by positivity) _) (prod_pos fun j hj => pow_pos ?_ _)
  have : (0 : ℝ) < j := by exact_mod_cast (mem_Ico.1 hj).1
  have := sinh_pos_iff.2 (show (0 : ℝ) < (j : ℝ) * g / 2 by positivity)
  positivity

/-- At the coupling of level `k` the continuation is the sine product up to a unit number. -/
theorem continuation_level_phase (N k : ℕ) (hN : 1 ≤ N) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * (((k + N : ℝ) ^ (-(N : ℝ) / 2) *
          ∏ j ∈ Icc 1 (N - 1), (2 * Real.sin (π * j / (k + N))) ^ (N - j) : ℝ) : ℂ) := by
  have hK : (0 : ℝ) < (k : ℝ) + N := by positivity
  set r : ℝ := (k + N : ℝ) ^ (-(N : ℝ) / 2) *
    ∏ j ∈ Icc 1 (N - 1), (2 * Real.sin (π * j / (k + N))) ^ (N - j) with hr
  have hsin : ∀ j ∈ Icc 1 (N - 1), 0 < Real.sin (π * j / ((k : ℝ) + N)) := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hj
    have hj1 : (0 : ℝ) < j := by exact_mod_cast h1
    have hj2 : (j : ℝ) < (k : ℝ) + N := by exact_mod_cast (show j < k + N by omega)
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hK]
    nlinarith [pi_pos]
  have hr0 : 0 < r := mul_pos (rpow_pos_of_pos hK _)
    (prod_pos fun j hj => pow_pos (mul_pos two_pos (hsin j hj)) _)
  have hnorm : ‖unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N))‖ = r := by
    rw [unitaryThreeSphereContinuation, norm_mul, norm_prod, hr]
    congr 1
    · have hx : 2 * π * Complex.I / ((k : ℂ) + N) / (2 * π) =
          Complex.I / (((k : ℝ) + N : ℝ) : ℂ) := by
        push_cast; field_simp
      have hy : Complex.I / (((k : ℝ) + N : ℝ) : ℂ) ≠ 0 :=
        div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hK.ne')
      rw [hx, show ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real, norm_div, Complex.norm_I, Complex.norm_real,
        norm_of_nonneg hK.le, one_div, inv_rpow hK.le, neg_div, rpow_neg hK.le]
    · refine prod_congr rfl fun j hj => ?_
      have harg : (j : ℂ) * (2 * π * Complex.I / ((k : ℂ) + N)) / 2 =
          ((π * j / ((k : ℝ) + N) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_pow, harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, norm_mul, norm_mul,
        Complex.norm_I, Complex.norm_real, Complex.norm_two, mul_one,
        norm_of_nonneg (hsin j hj).le]
  refine ⟨unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) / (r : ℂ), ?_, ?_⟩
  · rw [norm_div, hnorm, Complex.norm_real, norm_of_nonneg hr0.le, div_self hr0.ne']
  · rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]

/-- Barnes' `log G (N + 1)` less its terms that are not powers `N ^ (2 - 2 g)`. -/
noncomputable def barnesRest (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ((N : ℝ) - j) * log j -
    ((N : ℝ) ^ 2 / 2 * log N + (N : ℝ) / 2 * log (2 * π) - log N / 12)

/-- The smooth part of `log Z_N (t / N)`. -/
noncomputable def meshSum (t : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ((N : ℝ) - j) * logSinhc ((j : ℝ) * (t / N))

/-- The expansion of `log Z_N (t / N) - log (t / N) / 12` from those of its two parts. -/
theorem hasEvenExpansion_logPartition {t : ℝ} (ht : 0 < t) {b c : ℕ → ℝ}
    (hb : HasEvenExpansion barnesRest b) (hc : HasEvenExpansion (meshSum t) c) :
    HasEvenExpansion
      (fun N : ℕ => log (unitaryThreeSpherePartition N (t / N)) - 1 / 12 * log (t / N))
      ((fun g => if g = 0 then log t / 2 else if g = 1 then -(log t / 12) else 0) + b + c) := by
  refine (((hasEvenExpansion_leading _ _).add hb).add hc).congr ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : 0 < t / (N : ℝ) := div_pos ht hN0
  simp only [Pi.add_apply, barnesRest, meshSum]
  rw [partition_eq N hg, log_sinh_product hN hg, log_div ht.ne' hN0.ne']
  ring

/-- An expansion in `N ^ (2 - 2 g)` at every `t > 0` gives one in `(t / N) ^ (2 g - 2)` with unique
coefficient functions. -/
theorem existsUnique_genusCoefficients (a : ℝ → ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → ∃ c, HasEvenExpansion (a t) c) :
    ∃! F : ℕ → Set.Ioi (0 : ℝ) → ℝ, ∀ (t : Set.Ioi (0 : ℝ)) (G : ℕ),
      (fun N : ℕ => a t N - ∑ g ∈ range (G + 1), ((t : ℝ) / N) ^ (2 * (g : ℤ) - 2) * F g t)
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹ := by
  choose c hc using h
  have key : ∀ (t : ℝ), 0 < t → ∀ (g : ℕ) (N : ℕ) (x : ℝ),
      (t / N) ^ (2 * (g : ℤ) - 2) * x = t ^ (2 * (g : ℤ) - 2) * x * (N : ℝ) ^ (2 - 2 * (g : ℤ)) :=
    fun t _ g N x => by
      rw [div_zpow, show (2 - 2 * (g : ℤ)) = -(2 * (g : ℤ) - 2) by ring, zpow_neg]
      ring
  refine ⟨fun g t => c t t.2 g / (t : ℝ) ^ (2 * (g : ℤ) - 2), fun t G => ?_, fun F hF => ?_⟩
  · refine (hc t t.2 G).congr_left fun N => ?_
    congr 1
    refine sum_congr rfl fun g _ => ?_
    rw [key t t.2, mul_div_cancel₀ _ (zpow_ne_zero _ (ne_of_gt t.2))]
  · funext g t
    have hF' : HasEvenExpansion (a t) fun g => (t : ℝ) ^ (2 * (g : ℤ) - 2) * F g t := fun G => by
      refine (hF t G).congr_left fun N => ?_
      congr 1
      exact sum_congr rfl fun g _ => key t t.2 g N _
    have := congr_fun (hF'.unique (hc t t.2)) g
    change F g t = _
    rw [← this, mul_div_cancel_left₀ _ (zpow_ne_zero _ (ne_of_gt t.2))]

end GopakumarVafa
