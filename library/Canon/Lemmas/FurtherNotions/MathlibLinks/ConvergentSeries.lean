/-
Convergent power series in two variables: restricted series and germs of analytic functions.
-/
import Canon.PlaneCurve.Germ
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.RingTheory.MvPowerSeries.Restricted

/-!
# Convergent power series in two variables and Mathlib's analytic functions

The convergent power series in two variables are the germs at the origin of the functions that are
analytic in the sense of Mathlib.

## Main results

* `FurtherNotions.isConvergent_iff_isRestricted`: a series converges near the origin exactly when it is
  restricted, in the sense of Mathlib, for some positive radius.
* `FurtherNotions.isConvergent_iff_eventually_summable`: a series converges near the origin exactly when
  its terms are summable at all points of a neighbourhood of the origin.
* `FurtherNotions.hasFPowerSeriesAt_eval`: its value is an analytic function.
* `FurtherNotions.existsUnique_eval_eventuallyEq`: every analytic function is the value of one series.
-/

open MvPowerSeries Filter Topology

namespace FurtherNotions

/-- Agreement with Mathlib. A power series in two variables converges near the origin exactly when
it is a restricted power series for some positive radius. -/
theorem isConvergent_iff_isRestricted (f : MvPowerSeries (Fin 2) ℂ) :
    PlaneCurve.IsConvergent f ↔ ∃ r : ℝ, 0 < r ∧ IsRestricted (fun _ => r) f := by
  have hprod : ∀ (r : ℝ) (d : Fin 2 →₀ ℕ), d.prod (fun _ n => r ^ n) = r ^ (d 0 + d 1) :=
    fun r d => by
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, pow_add]
  constructor
  · rintro ⟨r, hr, C, hC⟩
    have hdeg : Tendsto (fun d : Fin 2 →₀ ℕ => d 0 + d 1) cofinite atTop := by
      refine tendsto_atTop.2 fun n => eventually_cofinite.2 ?_
      refine Set.Finite.of_injOn (f := fun d => (d 0, d 1))
        (t := (Finset.range n ×ˢ Finset.range n : Finset (ℕ × ℕ))) (fun d hd => ?_)
        (fun d _ e _ h => ?_) (Finset.finite_toSet _)
      · have hd : ¬ n ≤ d 0 + d 1 := hd
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        omega
      · rw [Prod.mk.injEq] at h
        exact Finsupp.ext fun i => by fin_cases i <;> simp [h.1, h.2]
    refine ⟨r / 2, by positivity, squeeze_zero (fun d => ?_) (fun d => ?_)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp hdeg).const_mul C)⟩
    · rw [hprod]
      positivity
    · rw [hprod, div_pow, ← div_eq_mul_inv, ← mul_div_assoc]
      gcongr
      exact hC d
  · rintro ⟨r, hr, h⟩
    obtain ⟨C, hC⟩ := h.bddAbove_range_of_cofinite
    exact ⟨r, hr, C, fun d => by rw [← hprod]; exact hC ⟨d, rfl⟩⟩

/-- The exponents of a monomial in two variables. -/
noncomputable def exponentEquiv : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ :=
  Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)

/-- A series in two variables as a formal series of multilinear maps on the plane. -/
noncomputable def multilinearSeries (f : MvPowerSeries (Fin 2) ℂ) :
    FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ := fun n =>
  ∑ p ∈ Finset.antidiagonal n, coeff (exponentEquiv.symm p) f •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap fun k =>
      if (k : ℕ) < p.1 then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

/-- The homogeneous parts of a series. -/
theorem multilinearSeries_apply (f : MvPowerSeries (Fin 2) ℂ) (n : ℕ) (z : ℂ × ℂ) :
    (multilinearSeries f n fun _ => z) =
      ∑ p ∈ Finset.antidiagonal n, coeff (exponentEquiv.symm p) f * z.1 ^ p.1 * z.2 ^ p.2 := by
  rw [multilinearSeries, sum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  subst hp
  simp [Fin.prod_univ_add, mul_assoc]

/-- The homogeneous parts of a convergent series decay geometrically. -/
theorem norm_multilinearSeries_le {f : MvPowerSeries (Fin 2) ℂ} {r C : ℝ} (hr : 0 < r)
    (h : ∀ d : Fin 2 →₀ ℕ, ‖coeff d f‖ * r ^ (d 0 + d 1) ≤ C) (n : ℕ) :
    ‖multilinearSeries f n‖ * r ^ n ≤ (n + 1) * C := by
  have hone : ∀ p : ℕ × ℕ, ‖(ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n)
      ℂ).compContinuousLinearMap fun k => if (k : ℕ) < p.1 then ContinuousLinearMap.fst ℂ ℂ ℂ
        else ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 := fun p => by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_
    split_ifs
    exacts [ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ, ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ]
  calc ‖multilinearSeries f n‖ * r ^ n
      ≤ (∑ p ∈ Finset.antidiagonal n, ‖coeff (exponentEquiv.symm p) f‖ * 1) * r ^ n := by
        gcongr
        refine norm_sum_le_of_le _ fun p _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hone p) (norm_nonneg _)
    _ ≤ ∑ _p ∈ Finset.antidiagonal n, C := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [mul_one, ← hp]
        exact h (exponentEquiv.symm p)
    _ = (n + 1) * C := by simp

/-- A convergent series converges absolutely near the origin. -/
theorem hasSum_eval (f : PlaneCurve.convergentSeries) {r C : ℝ} (hr : 0 < r)
    (h : ∀ d : Fin 2 →₀ ℕ, ‖coeff d f.1‖ * r ^ (d 0 + d 1) ≤ C) {y : ℂ × ℂ} (hy : ‖y‖ ≤ r / 2) :
    HasSum (fun p : ℕ × ℕ => coeff (exponentEquiv.symm p) f.1 * y.1 ^ p.1 * y.2 ^ p.2)
      (PlaneCurve.eval f y.1 y.2) := by
  have hgeo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hs : Summable fun d : Fin 2 →₀ ℕ => coeff d f.1 * y.1 ^ d 0 * y.2 ^ d 1 := by
    refine Summable.of_norm_bounded (((exponentEquiv.summable_iff).2 (hgeo.mul_of_nonneg hgeo
      (fun _ => by positivity) fun _ => by positivity)).mul_left C) fun d => ?_
    calc ‖coeff d f.1 * y.1 ^ d 0 * y.2 ^ d 1‖
        ≤ ‖coeff d f.1‖ * (r / 2) ^ d 0 * (r / 2) ^ d 1 := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          gcongr
          exacts [(norm_fst_le y).trans hy, (norm_snd_le y).trans hy]
      _ = ‖coeff d f.1‖ * r ^ (d 0 + d 1) * ((1 / 2) ^ d 0 * (1 / 2) ^ d 1) := by
          rw [div_eq_mul_one_div r, mul_pow, mul_pow, pow_add]
          ring
      _ ≤ C * ((1 / 2) ^ d 0 * (1 / 2) ^ d 1) := by
          gcongr
          exact h d
  have h1 := (exponentEquiv.symm.hasSum_iff
    (f := fun d : Fin 2 →₀ ℕ => coeff d f.1 * y.1 ^ d 0 * y.2 ^ d 1)).2 hs.hasSum
  exact h1

/-- A power series in two variables is convergent exactly when, at all points of a neighbourhood of
the origin, its terms are summable. -/
theorem isConvergent_iff_eventually_summable (f : MvPowerSeries (Fin 2) ℂ) :
    PlaneCurve.IsConvergent f ↔
      ∀ᶠ z : ℂ × ℂ in 𝓝 0, Summable fun d => coeff d f * z.1 ^ d 0 * z.2 ^ d 1 := by
  constructor
  · rintro ⟨r, hr, C, hC⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (half_pos hr)] with z hz
    exact (exponentEquiv.symm.summable_iff).1
      (hasSum_eval ⟨f, r, hr, C, hC⟩ hr hC (mem_ball_zero_iff.1 hz).le).summable
  · intro h
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h
    have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    have hs : Summable fun d : Fin 2 →₀ ℕ =>
        coeff d f * ((r / 2 : ℝ) : ℂ) ^ d 0 * ((r / 2 : ℝ) : ℂ) ^ d 1 :=
      h (((r / 2 : ℝ) : ℂ), ((r / 2 : ℝ) : ℂ)) (mem_ball_zero_iff.2 (by
        rw [Prod.norm_def, hr2, max_self]
        exact half_lt_self hr))
    obtain ⟨C, hC⟩ := hs.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    refine ⟨r / 2, half_pos hr, C, fun d => le_of_eq_of_le ?_ (hC ⟨d, rfl⟩)⟩
    dsimp only
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hr2, pow_add, mul_assoc]

/-- Agreement with Mathlib. The value of a convergent series in two variables is an analytic
function near the origin, with the series as its power series. -/
theorem hasFPowerSeriesAt_eval (f : PlaneCurve.convergentSeries) :
    HasFPowerSeriesAt (fun z : ℂ × ℂ => PlaneCurve.eval f z.1 z.2) (multilinearSeries f.1) 0 := by
  obtain ⟨r, hr, C, hC⟩ := f.2
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hC 0)
  let s : NNReal := ⟨r / 2, by positivity⟩
  refine ⟨s, FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_,
    ENNReal.coe_pos.2 (show 0 < r / 2 by positivity), fun {y} hy => ?_⟩
  · have h1 := norm_multilinearSeries_le hr hC n
    have h2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    change _ * (r / 2) ^ n ≤ C
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm C]
    exact h1.trans (by gcongr)
  · have hy : ‖y‖ < r / 2 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_coe_iff
        (norm_nonneg _)] at hy
      exact hy
    rw [zero_add]
    refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff).2
      (hasSum_eval f hr hC hy.le)).sigma fun n => ?_
    rw [multilinearSeries_apply, ← Finset.sum_coe_sort]
    exact hasSum_fintype _

/-- A convergent series is determined by its values near the origin. -/
theorem eq_of_eval_eventuallyEq {f g : PlaneCurve.convergentSeries}
    (h : (fun z : ℂ × ℂ => PlaneCurve.eval f z.1 z.2) =ᶠ[𝓝 0] fun z =>
      PlaneCurve.eval g z.1 z.2) : f = g := by
  have h0 := ((hasFPowerSeriesAt_eval f).sub (hasFPowerSeriesAt_eval g)).congr
    (h.mono fun z hz => sub_eq_zero.2 hz)
  refine Subtype.ext (MvPowerSeries.ext fun d => ?_)
  obtain ⟨⟨i, j⟩, rfl⟩ := exponentEquiv.symm.surjective d
  let P : Polynomial ℂ := ∑ k ∈ Finset.range (i + j + 1), Polynomial.monomial k
    (coeff (exponentEquiv.symm (k, i + j - k)) f.1 - coeff (exponentEquiv.symm (k, i + j - k)) g.1)
  have hP : P = 0 := Polynomial.funext fun t => by
    have h1 := h0.apply_eq_zero (i + j) (t, 1)
    have h2 : (multilinearSeries f.1 (i + j) fun _ => (t, 1)) -
      (multilinearSeries g.1 (i + j) fun _ => (t, 1)) = 0 := h1
    rw [multilinearSeries_apply, multilinearSeries_apply, ← Finset.sum_sub_distrib,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    rw [Polynomial.eval_zero, ← h2, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by simp
  have h3 := congrArg (Polynomial.coeff · i) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sub_eq_zero] using h3

/-- The part of a multilinear map on the plane that is of degree `i` in the first coordinate. -/
noncomputable def planePart {n : ℕ} (q : (ℂ × ℂ) [×n]→L[ℂ] ℂ) (i : ℕ) : ℂ :=
  ∑ s : Finset (Fin n) with s.card = i,
    q (s.piecewise (fun _ => ((1, 0) : ℂ × ℂ)) fun _ => (0, 1))

/-- A multilinear map on the diagonal, by monomials. -/
theorem apply_diagonal_eq_sum_planePart {n : ℕ} (q : (ℂ × ℂ) [×n]→L[ℂ] ℂ) (z : ℂ × ℂ) :
    (q fun _ => z) = ∑ p ∈ Finset.antidiagonal n, planePart q p.1 * z.1 ^ p.1 * z.2 ^ p.2 := by
  have h1 : (fun _ : Fin n => z) = (fun _ => (z.1, 0)) + fun _ => (0, z.2) := by
    funext k
    simp
  have h2 : ∀ s : Finset (Fin n), q (s.piecewise (fun _ => (z.1, 0)) fun _ => (0, z.2)) =
      q (s.piecewise (fun _ => ((1, 0) : ℂ × ℂ)) fun _ => (0, 1)) * z.1 ^ s.card *
        z.2 ^ (n - s.card) := fun s => by
    have h3 := q.map_smul_univ (fun k => if k ∈ s then z.1 else z.2)
      (s.piecewise (fun _ => ((1, 0) : ℂ × ℂ)) fun _ => (0, 1))
    have h4 : (fun k => (if k ∈ s then z.1 else z.2) •
        s.piecewise (fun _ => ((1, 0) : ℂ × ℂ)) (fun _ => (0, 1)) k) =
          s.piecewise (fun _ => (z.1, 0)) fun _ => (0, z.2) := by
      funext k
      by_cases hk : k ∈ s <;> simp [hk]
    rw [← h4, h3, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_univ_mem,
      ← Finset.compl_filter, Finset.filter_univ_mem, Finset.card_compl, Fintype.card_fin,
      smul_eq_mul]
    ring
  rw [h1, q.map_add_univ, ← Finset.sum_fiberwise_of_maps_to
    (g := fun s : Finset (Fin n) => (s.card, n - s.card)) (t := Finset.antidiagonal n) fun s _ =>
      Finset.mem_antidiagonal.2 (Nat.add_sub_cancel' (card_finset_fin_le s))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hj : n - p.1 = p.2 := by
    rw [← Finset.mem_antidiagonal.1 hp, Nat.add_sub_cancel_left]
  rw [planePart, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun s hs => ?_
  · exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (by rw [h, hj])⟩
  · rw [h2, (Finset.mem_filter.1 hs).2, hj]

/-- The part of a multilinear map is bounded by the map. -/
theorem norm_planePart_le {n : ℕ} (q : (ℂ × ℂ) [×n]→L[ℂ] ℂ) (i : ℕ) :
    ‖planePart q i‖ ≤ 2 ^ n * ‖q‖ := by
  have h : ∀ s : Finset (Fin n),
      ‖q (s.piecewise (fun _ => ((1, 0) : ℂ × ℂ)) fun _ => (0, 1))‖ ≤ ‖q‖ := fun s => by
    refine (q.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => ?_))
    by_cases hk : k ∈ s <;> simp [hk, Prod.norm_def]
  calc ‖planePart q i‖
      ≤ ∑ s : Finset (Fin n) with s.card = i, ‖q‖ := norm_sum_le_of_le _ fun s _ => h s
    _ ≤ ∑ _s : Finset (Fin n), ‖q‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
    _ = 2 ^ n * ‖q‖ := by simp

/-- Agreement with Mathlib. Every function of two variables that is analytic at the origin is there
the value of exactly one convergent series: the algebra of convergent series is that of the germs of
analytic functions. -/
theorem existsUnique_eval_eventuallyEq {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃! f : PlaneCurve.convergentSeries, g =ᶠ[𝓝 0] fun z => PlaneCurve.eval f z.1 z.2 := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos
  have hr0 : 0 < r := ENNReal.coe_pos.1 hr0
  obtain ⟨C, hC0, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr0 hr
  have hbound : ∀ n i : ℕ, ‖planePart (p n) i‖ * ((r : ℝ) / 2) ^ n ≤ C := fun n i =>
    calc ‖planePart (p n) i‖ * ((r : ℝ) / 2) ^ n
        ≤ 2 ^ n * ‖p n‖ * ((r : ℝ) / 2) ^ n := by
          gcongr
          exact norm_planePart_le _ _
      _ = ‖p n‖ * (r : ℝ) ^ n := by
          rw [div_pow]
          field_simp
      _ ≤ C := (le_div_iff₀ (pow_pos (NNReal.coe_pos.2 hr0) n)).1 (hC n)
  let f : PlaneCurve.convergentSeries := ⟨fun d => planePart (p (d 0 + d 1)) (d 0), r / 2,
    half_pos hr0, C, fun d => hbound (d 0 + d 1) (d 0)⟩
  have key : g =ᶠ[𝓝 0] fun z => PlaneCurve.eval f z.1 z.2 := by
    filter_upwards [hp.eventually_hasSum, (hasFPowerSeriesAt_eval f).eventually_hasSum] with z h1 h2
    rw [zero_add] at h1 h2
    refine h1.unique ?_
    convert! h2 using 1
    funext n
    rw [multilinearSeries_apply, apply_diagonal_eq_sum_planePart]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    subst hq
    rfl
  exact ⟨f, key, fun f' hf' => eq_of_eval_eventuallyEq (hf'.symm.trans key)⟩

end FurtherNotions
