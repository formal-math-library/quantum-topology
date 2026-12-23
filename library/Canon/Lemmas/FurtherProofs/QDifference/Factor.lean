import Canon.Lemmas.FurtherProofs.QDifference.Germs
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Solutions of first order of a linear `q`-difference equation

Over an algebraically closed complete ultrametric field, every linear `q`-difference equation whose
coefficients are meromorphic at zero has a solution `θ ^ (s * n ^ 2) * lam ^ n * ψ (θ ^ (2 * n))`,
where `ψ` is analytic at zero with `ψ 0 = 1`, after passing to a root of `θ`.  The number `s` is the
greatest slope of the Newton polygon of the equation, and `lam` is the smallest root of the
characteristic polynomial of this slope, which rules out small denominators.

## Main definition

* `FurtherProofs.QDifference.triangularSolution`: the coefficients of the power series `ψ`.

## Main results

* `FurtherProofs.QDifference.exists_analytic_solution`
* `FurtherProofs.QDifference.exists_firstOrder_solution`
-/

open Filter Topology Finset Polynomial

namespace FurtherProofs.QDifference

variable {K : Type*} [NontriviallyNormedField K]

/-- The Taylor coefficients of an analytic function grow at most geometrically. -/
theorem exists_coeff_of_analyticAt {f : K → K} (hf : AnalyticAt K f 0) :
    ∃ (γ : ℕ → K) (R : ℝ), 1 ≤ R ∧ (∀ n, ‖γ n‖ ≤ R ^ (n + 1)) ∧ γ 0 = f 0 ∧
      ∀ᶠ z in 𝓝 0, HasSum (fun n => γ n * z ^ n) (f z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨C, r, hC, hr, h⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  have hR : 1 ≤ max 1 (max C r) := le_max_left _ _
  refine ⟨p.coeff, max 1 (max C r), hR, fun n => ?_, ?_, ?_⟩
  · rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef, pow_succ']
    refine (h n).trans ?_
    gcongr
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · simpa using hp.coeff_zero (fun _ => 1)
  · simpa [mul_comm] using hasFPowerSeriesAt_iff.1 hp

/-- A power series whose coefficients grow at most geometrically converges absolutely near zero. -/
theorem eventually_summable {ψ : ℕ → K} {C R : ℝ} (hR : 0 < R) (h : ∀ n, ‖ψ n‖ ≤ C * R ^ n) :
    ∀ᶠ z in 𝓝 (0 : K), Summable fun n => ‖ψ n * z ^ n‖ := by
  filter_upwards [Metric.ball_mem_nhds (0 : K) (inv_pos.2 hR)] with z hz
  rw [mem_ball_zero_iff] at hz
  have h2 : R * ‖z‖ < 1 := by rwa [← lt_inv_mul_iff₀ hR, mul_one]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) h2).mul_left C)
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  gcongr
  exact h n

/-- A power series that converges absolutely near zero is analytic at zero. -/
theorem analyticAt_tsum [CompleteSpace K] {ψ : ℕ → K}
    (h : ∀ᶠ z in 𝓝 (0 : K), Summable fun n => ‖ψ n * z ^ n‖) :
    AnalyticAt K (fun z => ∑' n, ψ n * z ^ n) 0 := by
  refine ⟨FormalMultilinearSeries.ofScalars K ψ, hasFPowerSeriesAt_iff.2 ?_⟩
  filter_upwards [h] with z hz
  simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hz.of_norm.hasSum

/-- The solution with first member one of the triangular system `∑ j ≤ k, A k j * ψ j = 0` for
`k > 0`. -/
noncomputable def triangularSolution (A : ℕ → ℕ → K) : ℕ → K
  | 0 => 1
  | k + 1 => -(A (k + 1) (k + 1))⁻¹ * ∑ j : Fin (k + 1), A (k + 1) j * triangularSolution A j

/-- The first member of the solution. -/
theorem triangularSolution_zero (A : ℕ → ℕ → K) : triangularSolution A 0 = 1 := by
  rw [triangularSolution]

/-- The later members of the solution. -/
theorem triangularSolution_succ (A : ℕ → ℕ → K) (k : ℕ) : triangularSolution A (k + 1) =
    -(A (k + 1) (k + 1))⁻¹ * ∑ j ∈ range (k + 1), A (k + 1) j * triangularSolution A j := by
  rw [triangularSolution,
    ← Fin.sum_univ_eq_sum_range (fun j => A (k + 1) j * triangularSolution A j)]

/-- The solution satisfies the system. -/
theorem sum_mul_triangularSolution {A : ℕ → ℕ → K} {k : ℕ} (hk : A (k + 1) (k + 1) ≠ 0) :
    ∑ j ∈ range (k + 2), A (k + 1) j * triangularSolution A j = 0 := by
  rw [sum_range_succ, triangularSolution_succ A k]
  field_simp
  ring

/-- The solution grows at most geometrically. -/
theorem norm_triangularSolution_le [IsUltrametricDist K] {A : ℕ → ℕ → K} {R M : ℝ} (hR : 1 ≤ R)
    (hM : 1 ≤ M) (h : ∀ k j, j < k → ‖(A k k)⁻¹‖ * ‖A k j‖ ≤ M * R ^ (k - j)) (k : ℕ) :
    ‖triangularSolution A k‖ ≤ (M * R) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [triangularSolution_zero]
    | succ k =>
      rw [triangularSolution_succ, norm_mul, norm_neg, mul_comm, ← norm_mul, sum_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
      have hj' := mem_range.1 hj
      rw [mul_right_comm, norm_mul, norm_mul, mul_comm ‖A _ _‖]
      calc ‖(A (k + 1) (k + 1))⁻¹‖ * ‖A (k + 1) j‖ * ‖triangularSolution A j‖
          ≤ M * R ^ (k + 1 - j) * (M * R) ^ j :=
            mul_le_mul (h _ _ hj') (ih j hj') (norm_nonneg _) (by positivity)
        _ ≤ M ^ (k + 1 - j) * R ^ (k + 1 - j) * (M * R) ^ j := by
            gcongr
            exact le_self_pow₀ hM (by omega)
        _ = (M * R) ^ (k + 1) := by
            rw [← mul_pow, ← pow_add]
            congr 1
            omega

/-- **Analytic solutions of a linear `q`-difference equation.**  Let `lam` be a root of the
characteristic polynomial at zero such that the values of the polynomial at `q ^ k * lam` are
bounded below.  Then the equation has an analytic solution with value one at zero. -/
theorem exists_analytic_solution [CompleteSpace K] [IsUltrametricDist K] {d : ℕ} {c : ℕ → K → K}
    (hc : ∀ i ∈ range (d + 1), AnalyticAt K (c i) 0) {q lam : K} (hq : ‖q‖ ≤ 1)
    (h0 : ∑ i ∈ range (d + 1), c i 0 * lam ^ i = 0) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k, 0 < k → δ ≤ ‖∑ i ∈ range (d + 1), c i 0 * (q ^ k * lam) ^ i‖) :
    ∃ ψ : K → K, AnalyticAt K ψ 0 ∧ ψ 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, ∑ i ∈ range (d + 1), c i z * lam ^ i * ψ (q ^ i * z) = 0 := by
  choose! γ R hR hγ hγ0 hsum using fun i (hi : i ∈ range (d + 1)) =>
    exists_coeff_of_analyticAt (hc i hi)
  obtain ⟨S, hS1, hS⟩ : ∃ S : ℝ, 1 ≤ S ∧ ∀ i ∈ range (d + 1), R i ≤ S := by
    refine ⟨∑ i ∈ range (d + 1), R i, ?_, fun i hi => ?_⟩
    · exact (hR 0 (by simp)).trans (single_le_sum (f := R)
        (fun i hi => zero_le_one.trans (hR i hi)) (by simp))
    · exact single_le_sum (f := R) (fun i hi => zero_le_one.trans (hR i hi)) hi
  set A : ℕ → ℕ → K := fun k j => ∑ i ∈ range (d + 1), lam ^ i * γ i (k - j) * q ^ (i * j) with hA
  have hAkk : ∀ k, A k k = ∑ i ∈ range (d + 1), c i 0 * (q ^ k * lam) ^ i := fun k =>
    sum_congr rfl fun i hi => by
      rw [Nat.sub_self, hγ0 i hi, mul_pow, ← pow_mul, mul_comm k i]
      ring
  have hAle : ∀ k j, ‖A k j‖ ≤ max 1 ‖lam‖ ^ d * S ^ (k - j + 1) := fun k j => by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hq)).trans ?_
    have hi' := mem_range.1 hi
    gcongr
    · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    · exact (hγ i hi _).trans (pow_le_pow_left₀ (zero_le_one.trans (hR i hi)) (hS i hi) _)
  have hδk : ∀ k, 0 < k → δ ≤ ‖A k k‖ := fun k hk => (h k hk).trans_eq (by rw [hAkk])
  set M := max 1 (δ⁻¹ * (max 1 ‖lam‖ ^ d * S)) with hM
  set ψ := triangularSolution A with hψ
  have hψle : ∀ k, ‖ψ k‖ ≤ 1 * (M * S) ^ k := fun k => by
    rw [one_mul]
    refine norm_triangularSolution_le hS1 (le_max_left _ _) (fun k j hj => ?_) k
    have h1 := hδk k (by omega)
    calc ‖(A k k)⁻¹‖ * ‖A k j‖ ≤ δ⁻¹ * (max 1 ‖lam‖ ^ d * S ^ (k - j + 1)) := by
          rw [norm_inv]
          gcongr
          exact hAle k j
      _ = δ⁻¹ * (max 1 ‖lam‖ ^ d * S) * S ^ (k - j) := by ring
      _ ≤ M * S ^ (k - j) := by
          gcongr
          exact le_max_right _ _
  have hsumψ := eventually_summable (by positivity) hψle
  have hsumγ : ∀ᶠ z in 𝓝 (0 : K), ∀ i ∈ range (d + 1), Summable fun n => ‖γ i n * z ^ n‖ := by
    refine (eventually_all_finset _).2 fun i hi => ?_
    refine eventually_summable (C := R i) (zero_lt_one.trans_le (hR i hi)) fun n => ?_
    rw [← pow_succ']
    exact hγ i hi n
  refine ⟨fun z => ∑' n, ψ n * z ^ n, analyticAt_tsum hsumψ, ?_, ?_⟩
  · refine (tsum_eq_single 0 fun n hn => by simp [hn]).trans ?_
    simp [hψ, triangularSolution_zero]
  · have hsumψ' : ∀ᶠ z in 𝓝 (0 : K), ∀ i ∈ range (d + 1),
        Summable fun n => ‖ψ n * (q ^ i * z) ^ n‖ := by
      refine (eventually_all_finset _).2 fun i _ => ?_
      refine Tendsto.eventually (f := fun z => q ^ i * z) ?_ hsumψ
      have : Continuous fun z : K => q ^ i * z := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hsumψ', hsumγ, (eventually_all_finset _).2 hsum] with z h1 h2 h3
    have h4 : ∀ i ∈ range (d + 1), HasSum (fun n => z ^ n * ∑ j ∈ range (n + 1),
        lam ^ i * γ i (n - j) * q ^ (i * j) * ψ j)
        (c i z * lam ^ i * ∑' n, ψ n * (q ^ i * z) ^ n) := by
      intro i hi
      have h5 := (hasSum_sum_range_mul_of_summable_norm (h1 i hi) (h2 i hi)).mul_left (lam ^ i)
      rw [(h3 i hi).tsum_eq] at h5
      have h6 : ∀ n, z ^ n * ∑ j ∈ range (n + 1), lam ^ i * γ i (n - j) * q ^ (i * j) * ψ j =
          lam ^ i * ∑ j ∈ range (n + 1), ψ j * (q ^ i * z) ^ j * (γ i (n - j) * z ^ (n - j)) := by
        intro n
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have h7 : z ^ n = z ^ j * z ^ (n - j) := by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
        rw [h7, mul_pow, pow_mul]
        ring
      have h7 : c i z * lam ^ i * ∑' n, ψ n * (q ^ i * z) ^ n =
          lam ^ i * ((∑' n, ψ n * (q ^ i * z) ^ n) * c i z) := by ring
      simpa only [h6, h7] using h5
    refine (hasSum_sum h4).unique ?_
    convert hasSum_zero with n
    rw [← mul_sum, sum_comm]
    simp only [← sum_mul]
    cases n with
    | zero =>
      have h5 : ∑ i ∈ range (d + 1), lam ^ i * γ i 0 = 0 := by
        rw [← h0]
        exact sum_congr rfl fun i hi => by rw [hγ0 i hi, mul_comm]
      simp [h5]
    | succ n =>
      have h5 := hδk (n + 1) n.succ_pos
      rw [sum_mul_triangularSolution (A := A) (norm_pos_iff.1 (hδ.trans_le h5)), mul_zero]

/-- Over an algebraically closed ultrametric field, a polynomial without zero at the origin has
constant norm up to its smallest root. -/
theorem exists_root_norm_eval_eq [IsUltrametricDist K] [IsAlgClosed K] {P : K[X]}
    (h0 : P.eval 0 ≠ 0) (hd : P.natDegree ≠ 0) :
    ∃ lam, lam ≠ 0 ∧ P.eval lam = 0 ∧ ∀ t, ‖t‖ < ‖lam‖ → ‖P.eval t‖ = ‖P.eval 0‖ := by
  classical
  have hP : P ≠ 0 := fun h => hd (by rw [h, natDegree_zero])
  obtain ⟨lam, hlam, hmin⟩ : ∃ lam ∈ P.roots.toFinset, ∀ r ∈ P.roots.toFinset, ‖lam‖ ≤ ‖r‖ := by
    refine exists_min_image _ _ ?_
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P fun h => hd (natDegree_eq_of_degree_eq_some h)
    exact ⟨r, by rwa [Multiset.mem_toFinset, mem_roots hP]⟩
  rw [Multiset.mem_toFinset, mem_roots hP] at hlam
  refine ⟨lam, ?_, hlam, fun t ht => ?_⟩
  · rintro rfl
    exact h0 hlam
  · have h1 : ∀ t, ‖P.eval t‖ = ‖P.leadingCoeff‖ * (P.roots.map fun r => ‖t - r‖).prod := by
      intro t
      rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul]
      congr 1
      exact (map_multiset_prod (normHom : K →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)
    rw [h1, h1]
    congr 2
    refine Multiset.map_congr rfl fun r hr => ?_
    have h2 : ‖t‖ < ‖r‖ := ht.trans_le (hmin r (Multiset.mem_toFinset.2 hr))
    rw [zero_sub, norm_neg, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h2.ne), norm_neg,
      max_eq_right h2.le]

/-- **Solutions of first order.**  A linear recursion over the ring `germs θ` whose outer
coefficients are not eventually zero has a solution without late zeros whose successive quotients
lie in the ring, after passing to a root of `θ`. -/
theorem exists_firstOrder_solution [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K]
    {θ : Kˣ} (hθ : ‖(θ : K)‖ < 1) {d : ℕ} (hd : 0 < d) {a : ℕ → ℕ → K}
    (ha : ∀ i ∈ range (d + 1), a i ∈ germs θ) (ha0 : ¬ ∀ᶠ n in atTop, a 0 n = 0)
    (had : ¬ ∀ᶠ n in atTop, a d n = 0) :
    ∃ (e : ℕ) (η : Kˣ) (h : ℕ → K), e ≠ 0 ∧ η ^ e = θ ∧ (∀ᶠ n in atTop, h n ≠ 0) ∧
      (fun n => h (n + 1) / h n) ∈ germs η ∧
      ∀ᶠ n in atTop, ∑ i ∈ range (d + 1), a i n * h (n + i) = 0 := by
  classical
  choose! m g hg hg0 hag using fun i hi => exists_analytic_factor hθ (ha i hi)
  have hne : ∀ i ∈ range (d + 1), (¬ ∀ᶠ n in atTop, a i n = 0) → g i 0 ≠ 0 := fun i hi h =>
    (hg0 i hi).resolve_right fun h1 => h ((hag i hi).mono fun n hn => by
      rw [hn, h1, Pi.zero_apply, mul_zero])
  have hg00 := hne 0 (by simp) ha0
  have hgd0 := hne d (by simp) had
  obtain ⟨j, hj, hmax⟩ := exists_max_image ((Icc 1 d).filter fun i => g i 0 ≠ 0)
    (fun i => ((m 0 - m i : ℤ) : ℚ) / i) ⟨d, by simpa using ⟨hd, hgd0⟩⟩
  rw [mem_filter, mem_Icc] at hj
  obtain ⟨⟨hj1, hjd⟩, hgj0⟩ := hj
  have hj' : j ∈ range (d + 1) := mem_range.2 (by omega)
  set s : ℤ := m 0 - m j with hs
  set N : ℕ → ℤ := fun i => j * (m i - m 0) + s * i with hN
  have hN0 : ∀ i ∈ range (d + 1), g i 0 ≠ 0 → 0 ≤ N i := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [hN]
    · have h1 := hmax i (by
        rw [mem_filter, mem_Icc]
        exact ⟨⟨hi0, by have := mem_range.1 hi; omega⟩, h⟩)
      rw [div_le_div_iff₀ (by exact_mod_cast hi0) (by exact_mod_cast hj1)] at h1
      have h2 : (m 0 - m i) * (j : ℤ) ≤ (m 0 - m j) * (i : ℤ) := by exact_mod_cast h1
      simp only [hN, hs]
      linarith
  obtain ⟨η', hη'⟩ := IsAlgClosed.exists_pow_nat_eq (θ : K) hj1
  have hη0 : η' ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hη'
    exact θ.ne_zero hη'.symm
  set η : Kˣ := Units.mk0 η' hη0 with hη
  have hηθ : η ^ j = θ := Units.ext hη'
  have hη1 : ‖(η : K)‖ < 1 := by
    have h1 : ‖(η : K)‖ ^ j = ‖(θ : K)‖ := by rw [← norm_pow, ← hη']; rfl
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 (h1 ▸ hθ)
  set c : ℕ → K → K := fun i z => ((η ^ (s * (i : ℤ) ^ 2) : Kˣ) : K) * z ^ (N i).toNat * g i (z ^ j)
    with hc
  have hcan : ∀ i ∈ range (d + 1), AnalyticAt K (c i) 0 := fun i hi => by
    have h1 : AnalyticAt K (g i) ((fun z : K => z ^ j) 0) := by
      simpa [zero_pow (by omega : j ≠ 0)] using hg i hi
    have h2 := h1.comp (f := fun z : K => z ^ j) (by fun_prop)
    exact (analyticAt_const.mul (analyticAt_id.pow _)).mul h2
  have hj0 : (0 : K) ^ j = 0 := zero_pow (by omega)
  have hc0 : c 0 0 = g 0 0 := by simp [hc, hN, hj0]
  have hcj : c j 0 = ((η ^ (s * (j : ℤ) ^ 2) : Kˣ) : K) * g j 0 := by
    have h1 : N j = 0 := by
      simp only [hN, hs]
      ring
    simp [hc, h1, hj0]
  set P : K[X] := ∑ i ∈ range (d + 1), C (c i 0) * X ^ i with hP
  have hPeval : ∀ t, P.eval t = ∑ i ∈ range (d + 1), c i 0 * t ^ i := fun t => by
    simp [hP, eval_finsetSum]
  have hP0 : P.eval 0 = g 0 0 := by
    rw [hPeval, sum_range_succ', sum_eq_zero fun i _ => by simp, hc0]
    simp
  have hPdeg : P.natDegree ≠ 0 := by
    have h1 : P.coeff j = c j 0 := by
      rw [hP, finsetSum_coeff]
      simp [coeff_C_mul, coeff_X_pow, hjd]
    intro h2
    have h3 : P.coeff j ≠ 0 := by
      rw [h1, hcj]
      exact mul_ne_zero (Units.ne_zero _) hgj0
    exact h3 (coeff_eq_zero_of_natDegree_lt (by omega))
  obtain ⟨lam, hlam0, hlam, hmin⟩ := exists_root_norm_eval_eq (hP0 ▸ hg00) hPdeg
  obtain ⟨ψ, hψ, hψ0, hψeq⟩ := exists_analytic_solution hcan (q := (η : K) ^ 2) (lam := lam)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hη1.le) ((hPeval lam).symm.trans hlam)
    (δ := ‖P.eval 0‖) (by rw [hP0]; exact norm_pos_iff.2 hg00) (fun k hk => by
      rw [← hPeval]
      refine (hmin _ ?_).ge
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hlam0) (pow_lt_one₀ (by positivity)
        (pow_lt_one₀ (norm_nonneg _) hη1 two_ne_zero) hk.ne'))
  have hlim := (tendsto_pow_two_mul hη1).mono_right nhdsWithin_le_nhds
  have hψ1 : ∀ᶠ n : ℕ in atTop, ψ ((η : K) ^ (2 * n)) ≠ 0 :=
    hlim.eventually (hψ.continuousAt.eventually_ne (by rw [hψ0]; exact one_ne_zero))
  set h : ℕ → K := fun n => ((η ^ (s * (n : ℤ) ^ 2) : Kˣ) : K) * lam ^ n * ψ ((η : K) ^ (2 * n))
    with hh
  have hhne : ∀ᶠ n in atTop, h n ≠ 0 := hψ1.mono fun n hn =>
    mul_ne_zero (mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ hlam0)) hn
  refine ⟨j, η, h, by omega, hηθ, hhne, ?_, ?_⟩
  · refine ⟨fun z => ((η : K) ^ s * lam) * z ^ s * ψ ((η : K) ^ 2 * z) / ψ z, ?_, ?_⟩
    · exact (((MeromorphicAt.const _ _).mul ((MeromorphicAt.id 0).zpow s)).mul
        (meromorphicAt_comp_mul hψ.meromorphicAt _)).div hψ.meromorphicAt
    · filter_upwards [hψ1] with n hn
      have h1 : ((η ^ (s * ((n + 1 : ℕ) : ℤ) ^ 2) : Kˣ) : K) =
          ((η ^ (s * (n : ℤ) ^ 2) : Kˣ) : K) * ((η : K) ^ s * ((η : K) ^ (2 * n)) ^ s) := by
        rw [← zpow_natCast (η : K) (2 * n), ← zpow_mul, ← zpow_add₀ η.ne_zero,
          ← Units.val_zpow_eq_zpow_val,
          ← Units.val_mul, ← zpow_add]
        congr 2
        push_cast
        ring
      have h2 : (η : K) ^ (2 * (n + 1)) = (η : K) ^ 2 * (η : K) ^ (2 * n) := by ring
      have h3 := Units.ne_zero (η ^ (s * (n : ℤ) ^ 2))
      simp only [hh, h1, h2, pow_succ lam n]
      have h4 := pow_ne_zero n hlam0
      field_simp
  · have hall := (eventually_all_finset (range (d + 1))).2 hag
    filter_upwards [hall, hlim.eventually hψeq] with n h1 h2
    set z := (η : K) ^ (2 * n) with hz
    have hz0 : z ≠ 0 := pow_ne_zero _ hη0
    have h3 : ∀ i ∈ range (d + 1), a i n * h (n + i) =
        ((η ^ (s * (n : ℤ) ^ 2) : Kˣ) : K) * lam ^ n * z ^ (j * m 0) *
          (c i z * lam ^ i * ψ (((η : K) ^ 2) ^ i * z)) := by
      intro i hi
      have h4 : (θ : K) ^ (2 * n) = z ^ j := by
        rw [hz, ← hηθ, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]
      rw [h1 i hi, h4]
      rcases hg0 i hi with h5 | h5
      · have h6 : ((η ^ (s * ((n + i : ℕ) : ℤ) ^ 2) : Kˣ) : K) =
            ((η ^ (s * (n : ℤ) ^ 2) : Kˣ) : K) * z ^ (s * i) *
              ((η ^ (s * (i : ℤ) ^ 2) : Kˣ) : K) := by
          rw [hz, ← zpow_natCast (η : K) (2 * n), ← zpow_mul, ← Units.val_zpow_eq_zpow_val,
            ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
          congr 2
          push_cast
          ring
        have h7 : (η : K) ^ (2 * (n + i)) = ((η : K) ^ 2) ^ i * z := by
          rw [hz]
          ring
        have h8 : z ^ (N i).toNat = z ^ N i := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (hN0 i hi h5)]
        have h9 : (z ^ j) ^ m i * z ^ (s * i) = z ^ (j * m 0) * z ^ N i := by
          rw [← zpow_natCast z j, ← zpow_mul, ← zpow_add₀ hz0, ← zpow_add₀ hz0]
          congr 1
          simp only [hN]
          ring
        simp only [hh, hc, h6, h7, h8, pow_add lam n i]
        linear_combination (g i (z ^ j) * ((η ^ (s * (n : ℤ) ^ 2) : Kˣ) : K) *
          ((η ^ (s * (i : ℤ) ^ 2) : Kˣ) : K) * lam ^ n * lam ^ i * ψ (((η : K) ^ 2) ^ i * z)) * h9
      · simp [hc, h5]
    rw [sum_congr rfl h3, ← mul_sum, h2, mul_zero]

end FurtherProofs.QDifference
