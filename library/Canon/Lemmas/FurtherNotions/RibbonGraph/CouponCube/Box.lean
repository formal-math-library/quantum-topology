/-
A box round a flat square with legs, in which the legs are vertical.
-/
import Canon.Lemmas.RibbonGraph.Surface.Confine
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A box round a flat square with legs

Curves leave a flat upright square of space through its bottom and its top side, with a vector
along each. A thin box round the square is bent so that the curves become vertical lines in it, at
given places, and the vectors become the direction across the square. It is bent by a small smooth
displacement of space, a sum of bump functions with coefficients that depend on the height.

## Main definitions

* `FurtherNotions.CouponCube.boxHeight`, `FurtherNotions.CouponCube.boxBase`,
  `FurtherNotions.CouponCube.boxMap`: the box.

## Main results

* `FurtherNotions.CouponCube.exists_increasing`: an increasing function with given increasing values.
* `FurtherNotions.CouponCube.exists_straightener`: the displacement, and a shear with it.
* `FurtherNotions.CouponCube.exists_box`: the box for given curves.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology NNReal

noncomputable section

namespace FurtherNotions.CouponCube

/-! ### The displacement -/

/-- A smooth increasing function with given increasing values at finitely many points. -/
theorem exists_increasing_aux (k : ℕ) {A B : ℕ → ℝ} (hA : ∀ i < k, A i < A (i + 1))
    (hB : ∀ i < k, B i < B (i + 1)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ ∀ j ≤ k, φ (A j) = B j := by
  -- a slope below all the slopes between consecutive points
  obtain ⟨μ, hμ, hμk⟩ : ∃ μ > 0, ∀ i < k, μ * (A (i + 1) - A i) ≤ B (i + 1) - B i := by
    have h : ∀ i ∈ Finset.range k, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
        μ * (A (i + 1) - A i) ≤ B (i + 1) - B i := by
      intro i hi
      have hc : Tendsto (fun μ : ℝ => μ * (A (i + 1) - A i)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun μ : ℝ => μ * (A (i + 1) - A i) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (hc.eventually (gt_mem_nhds (sub_pos.2 (hB i (Finset.mem_range.1 hi))))).mono
        fun _ h => h.le
    obtain ⟨μ, h1, h2⟩ := (((Finset.eventually_all _).2 h).and self_mem_nhdsWithin).exists
    exact ⟨μ, h2, fun i hi => h1 i (Finset.mem_range.2 hi)⟩
  set h : ℕ → ℝ := fun i => B (i + 1) - B i - μ * (A (i + 1) - A i) with hh
  set T : ℕ → ℝ → ℝ := fun i t => Real.smoothTransition ((t - A i) / (A (i + 1) - A i)) with hT
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i => Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun t => B 0 + μ * (t - A 0) + ∑ i ∈ Finset.range k, h i * T i t, ?_, fun t => ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (ContDiff.sum fun i _ => contDiff_const.mul (hTs i))
  · have hd : ∀ i, HasDerivAt (T i) (deriv (T i) t) t := fun i =>
      ((hTs i).differentiable (by simp) t).hasDerivAt
    have h0 : HasDerivAt (fun t => B 0 + μ * (t - A 0) + ∑ i ∈ Finset.range k, h i * T i t)
        (μ + ∑ i ∈ Finset.range k, h i * deriv (T i) t) t := by
      have h1 : HasDerivAt (fun t => B 0 + μ * (t - A 0)) μ t := by
        simpa using (((hasDerivAt_id t).sub_const (A 0)).const_mul μ).const_add (B 0)
      exact h1.add (HasDerivAt.fun_sum fun i _ => (hd i).const_mul (h i))
    rw [h0.deriv]
    refine add_pos_of_pos_of_nonneg hμ (Finset.sum_nonneg fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    refine mul_nonneg (sub_nonneg.2 (hμk i hi')) (Monotone.deriv_nonneg ?_)
    intro s s' hss
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hss _) (sub_pos.2 (hA i hi')).le)
  · intro j hj
    have hmono : ∀ i i', i ≤ i' → i' ≤ k → A i ≤ A i' := by
      intro i i' hii
      induction i', hii using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n _ ih => exact fun hn => (ih (by omega)).trans (hA n (by omega)).le
    have hval : ∀ i ∈ Finset.range k, h i * T i (A j) = if i < j then h i else 0 := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hpos := sub_pos.2 (hA i hi')
      split_ifs with hij
      · have : T i (A j) = 1 := Real.smoothTransition.one_of_one_le
          ((one_le_div hpos).2 (sub_le_sub_right (hmono _ _ hij hj) _))
        rw [this, mul_one]
      · have : T i (A j) = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmono j i (by omega) hi'.le)) hpos.le)
        rw [this, mul_zero]
    show B 0 + μ * (A j - A 0) + ∑ i ∈ Finset.range k, h i * T i (A j) = B j
    rw [Finset.sum_congr rfl hval, ← Finset.sum_filter]
    have hf : Finset.filter (fun i => i < j) (Finset.range k) = Finset.range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, hh, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
      Finset.sum_range_sub]
    ring

/-- A finite sequence with a value put before it and a value put after it. -/
def bordered (lo hi : ℝ) {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then lo else if h : i - 1 < n then a ⟨i - 1, h⟩ else hi

/-- A strictly increasing sequence between two values stays strictly increasing when they are put
before and after it. -/
theorem bordered_lt {lo hi : ℝ} {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (ha1 : ∀ j, a j ∈ Ioo lo hi) (h : lo < hi) {i : ℕ} (hi' : i < n + 1) :
    bordered lo hi a i < bordered lo hi a (i + 1) := by
  unfold bordered
  rw [if_neg (Nat.succ_ne_zero i)]
  simp only [Nat.add_sub_cancel]
  split_ifs with h1 h2 h2 h3 h3 <;>
    first
    | exact (ha1 _).1
    | exact h
    | exact ha (Fin.mk_lt_mk.2 (by omega))
    | exact (ha1 _).2
    | omega

/-- A smooth increasing function that widens the unit interval and has given increasing values at
finitely many points of it. -/
theorem exists_increasing {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (ha1 : ∀ j, a j ∈ Ioo (0 : ℝ) 1) (hx : StrictMono x) (hx1 : ∀ j, x j ∈ Ioo (0 : ℝ) 1) {m : ℝ}
    (hm : 0 < m) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ 0 = -m ∧ φ 1 = 1 + m ∧
      ∀ j, φ (a j) = x j := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_increasing_aux (A := bordered 0 1 a)
    (B := bordered (-m) (1 + m) x) (n + 1) (fun i hi => bordered_lt ha ha1 zero_lt_one hi)
    (fun i hi => bordered_lt hx (fun j => ⟨by linarith [(hx1 j).1], by linarith [(hx1 j).2]⟩)
      (by linarith) hi)
  refine ⟨φ, h1, h2, by simpa [bordered] using h3 0 (by omega), ?_, fun j => ?_⟩
  · simpa [bordered] using h3 (n + 1) le_rfl
  · simpa [bordered] using h3 (j + 1) (by omega)

/-- Smooth functions of the plane, one for each of finitely many distinct points, that are `1`
near their point and vanish near the other points. -/
theorem exists_bumps {ι : Type*} [Finite ι] {P : ι → ℝ × ℝ} (hP : Function.Injective P) :
    ∃ (B : ι → ℝ × ℝ → ℝ) (L r : ℝ), 0 ≤ L ∧ 0 < r ∧ (∀ p, ContDiff ℝ ∞ (B p)) ∧
      (∀ p z, |B p z| ≤ 1) ∧ (∀ p z z', |B p z - B p z'| ≤ L * dist z z') ∧
      ∀ p, ∀ z ∈ Metric.closedBall (P p) r, B p z = 1 ∧ ∀ p', p' ≠ p → B p' z = 0 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨r, hr, hrP⟩ : ∃ r > 0, ∀ p p', p ≠ p' → 3 * r ≤ dist (P p) (P p') := by
    have h : ∀ p p', ∀ᶠ r in 𝓝[>] (0 : ℝ), p ≠ p' → 3 * r ≤ dist (P p) (P p') := by
      intro p p'
      by_cases hpp : p = p'
      · exact Eventually.of_forall fun _ h => absurd hpp h
      · have hc : Tendsto (fun r : ℝ => 3 * r) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun r : ℝ => 3 * r := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (hc.eventually (gt_mem_nhds (dist_pos.2 (hP.ne hpp)))).mono fun _ h _ => h.le
    obtain ⟨r, h1, h2⟩ := ((eventually_all.2 fun p => eventually_all.2 (h p)).and
      self_mem_nhdsWithin).exists
    exact ⟨r, h2, h1⟩
  let β : ∀ p, ContDiffBump (P p) := fun p => ⟨r, 2 * r, hr, by linarith⟩
  have hL : ∀ p, ∃ L : ℝ≥0, LipschitzWith L (β p) := fun p =>
    (β p).contDiff.lipschitzWith_of_hasCompactSupport (n := 1) (β p).hasCompactSupport (by simp)
  choose L hL using hL
  refine ⟨fun p => β p, ∑ p, (L p : ℝ), r, Finset.sum_nonneg fun p _ => (L p).2, hr,
    fun p => (β p).contDiff, fun p z => ?_, fun p z z' => ?_, fun p z hz => ⟨?_, fun p' hp' => ?_⟩⟩
  · rw [abs_of_nonneg (β p).nonneg]
    exact (β p).le_one
  · rw [← Real.dist_eq]
    exact ((hL p).dist_le_mul z z').trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun p => (L p : ℝ)) (fun p _ => (L p).2) (Finset.mem_univ p))
        dist_nonneg)
  · exact (β p).one_of_mem_closedBall hz
  · refine (β p').zero_of_le_dist ?_
    have h1 := hrP p p' hp'.symm
    have h2 := dist_triangle (P p) z (P p')
    have h3 : dist (P p) z ≤ r := by rw [dist_comm]; exact hz
    show 2 * r ≤ dist z (P p')
    linarith

/-- A smooth map of the line into a short interval that is the identity near its middle. -/
theorem exists_clock (l : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ y, |θ y - l| < 2 * δ) ∧ ∀ y, |y - l| ≤ δ → θ y = y := by
  obtain ⟨ρ, h1, h2, h3⟩ := RibbonGraphB.exists_smooth_retraction (δ := 1 / 2) (by norm_num)
  refine ⟨fun y => l - δ + 2 * δ * ρ ((y - l + δ) / (2 * δ)), ?_, fun y => ?_, fun y hy => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (h1.comp (by fun_prop)))
  · have h := h2 ((y - l + δ) / (2 * δ))
    rw [abs_lt]
    constructor <;> nlinarith [h.1, h.2]
  · obtain ⟨h4, h5⟩ := abs_le.1 hy
    have h := (h3 ((y - l + δ) / (2 * δ)) ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩).eq_of_nhds
    simp only [h, id_eq]
    field_simp
    ring

/-- Smooth functions of the height, one for each of finitely many points `(x p, l p)` of the
plane, spread to a smooth function of the plane that takes their values on the vertical lines
through these points. -/
theorem exists_spread {ι : Type*} [Finite ι] {x l : ι → ℝ}
    (hP : Function.Injective fun p => (x p, l p)) : ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
      ∀ w : ι → ℝ → ℝ, (∀ p, ContDiff ℝ ∞ (w p)) → ∀ c, 0 ≤ c → (∀ p y, |w p y| ≤ c) →
        ∃ W : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∀ z, |W z| ≤ K * c) ∧
          (∀ a a' y, |W (a, y) - W (a', y)| ≤ K * c * |a - a'|) ∧
          ∀ p y, |y - l p| ≤ r → W (x p, y) = w p y := by
  classical
  cases nonempty_fintype ι
  obtain ⟨B, L, r, hL, hr, hB, hB1, hBL, hBP⟩ := exists_bumps hP
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine ⟨Fintype.card ι * (1 + L) + 1, r, by positivity, hr, fun w hw c hc0 hc =>
    ⟨fun z => ∑ p, B p z * w p z.2, ContDiff.sum fun p _ => (hB p).mul ((hw p).comp contDiff_snd),
      fun z => ?_, fun a a' y => ?_, fun p y hy => ?_⟩⟩
  · calc |∑ p, B p z * w p z.2| ≤ ∑ p, |B p z * w p z.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : ι, c := Finset.sum_le_sum fun p _ => by
          rw [abs_mul]
          exact (mul_le_mul (hB1 p z) (hc p z.2) (abs_nonneg _) zero_le_one).trans (one_mul c).le
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hc0
  · have hd : dist (a, y) (a', y) = |a - a'| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_eq_left (abs_nonneg _)
    calc |∑ p, B p (a, y) * w p y - ∑ p, B p (a', y) * w p y|
        = |∑ p, (B p (a, y) - B p (a', y)) * w p y| := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun p _ => (sub_mul _ _ _).symm)
      _ ≤ ∑ p, |(B p (a, y) - B p (a', y)) * w p y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : ι, L * |a - a'| * c := Finset.sum_le_sum fun p _ => by
          rw [abs_mul]
          exact mul_le_mul ((hBL p _ _).trans_eq (by rw [hd])) (hc p y) (abs_nonneg _)
            (by positivity)
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h1 : 0 ≤ c * |a - a'| := by positivity
          nlinarith [mul_nonneg hN h1]
  · have hz : (x p, y) ∈ Metric.closedBall (x p, l p) r := by
      rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_le hr.le hy
    obtain ⟨h1, h2⟩ := hBP p _ hz
    show ∑ p', B p' (x p, y) * w p' y = w p y
    rw [Finset.sum_eq_single p (fun p' _ hp' => by rw [h2 p' hp', zero_mul])
      (fun h => absurd (Finset.mem_univ p) h), h1, one_mul]

/-- Properties that hold near finitely many points hold on windows of one width. -/
theorem exists_window {ι : Type*} [Finite ι] {l : ι → ℝ} {P : ι → ℝ → Prop}
    (h : ∀ p, ∀ᶠ y in 𝓝 (l p), P p y) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, δ ≤ r ∧ ∀ p y, |y - l p| < 2 * δ → P p y := by
  have h1 : ∀ p, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y, |y - l p| < 2 * δ → P p y := by
    intro p
    obtain ⟨d, hd, hP⟩ := Metric.eventually_nhds_iff.1 (h p)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd))] with δ hδ y hy
    exact hP (by rw [Real.dist_eq]; linarith)
  obtain ⟨δ, ⟨h2, h3⟩, h4⟩ := (((eventually_all.2 h1).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))).and self_mem_nhdsWithin).exists
  exact ⟨δ, h4, h3.le, h2⟩

/-- A sheared and displaced family of vertical lines through given points of the sides of a strip,
as close to the vertical lines as one wants: `u`, `v` are the displacements along the first and the
second coordinate on the lines through the points, and `f` the shear. -/
theorem exists_straightener {ι : Type*} [Finite ι] {x l : ι → ℝ}
    (hP : Function.Injective fun p => (x p, l p)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {u v f : ι → ℝ → ℝ}
    (hu : ∀ p, ContDiffOn ℝ ∞ (u p) (Ioo (l p - δ₀) (l p + δ₀)))
    (hv : ∀ p, ContDiffOn ℝ ∞ (v p) (Ioo (l p - δ₀) (l p + δ₀)))
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (Ioo (l p - δ₀) (l p + δ₀)))
    (hu0 : ∀ p, u p (l p) = 0) (hv0 : ∀ p, v p (l p) = x p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (Z D F : ℝ × ℝ → ℝ) (η δ : ℝ), 0 < η ∧ η ≤ ρ ∧ 0 < δ ∧ δ ≤ ρ ∧ δ < δ₀ ∧ ContDiff ℝ ∞ Z ∧
      ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ F ∧ (∀ z, |Z z| < η) ∧ (∀ z, |D z| + η * |F z| ≤ ρ) ∧
      (∀ a a' y, |D (a, y) - D (a', y)| + η * |F (a, y) - F (a', y)| +
        |F (a, y)| * |Z (a, y) - Z (a', y)| ≤ 1 / 2 * |a - a'|) ∧
      ∀ p y, |y - l p| ≤ δ →
        Z (x p, y) = u p y ∧ D (x p, y) = v p y - x p ∧ F (x p, y) = f p y := by
  classical
  cases nonempty_fintype ι
  obtain ⟨K, r, hK, hr, hspread⟩ := exists_spread hP
  set c : ℝ := ∑ p, |f p (l p)| + 1 with hc
  have hc0 : 0 < c := by positivity
  have hKc : 0 < K * c := mul_pos hK hc0
  -- the thickness
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η > 0, η ≤ ρ ∧ η * (K * c) ≤ ρ / 2 ∧ η * (K * c) ≤ 1 / 8 := by
    refine ⟨min ρ (min (ρ / 2) (1 / 8) / (K * c)), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hKc.le).trans
        ((div_mul_cancel₀ _ hKc.ne').le.trans (min_le_left _ _))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hKc.le).trans
        ((div_mul_cancel₀ _ hKc.ne').le.trans (min_le_right _ _))
  -- the size of the displacements
  obtain ⟨e, he, he1, he2, he3, he4⟩ : ∃ e > 0, K * e < η ∧ K * e ≤ ρ / 2 ∧ K * e ≤ 1 / 8 ∧
      K * c * (K * e) ≤ 1 / 8 := by
    have hm : 0 < min (η / 2) (min (ρ / 2) (min (1 / 8) (1 / 8 / (K * c)))) := by positivity
    refine ⟨min (η / 2) (min (ρ / 2) (min (1 / 8) (1 / 8 / (K * c)))) / K, by positivity, ?_⟩
    rw [mul_div_cancel₀ _ hK.ne']
    refine ⟨(min_le_left _ _).trans_lt (half_lt_self hη),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    calc _ ≤ K * c * (1 / 8 / (K * c)) := mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hKc.le
      _ = _ := mul_div_cancel₀ _ hKc.ne'
  -- the window
  have hmem : ∀ p, Ioo (l p - δ₀) (l p + δ₀) ∈ 𝓝 (l p) := fun p =>
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨δ, hδ, hδr, hwin⟩ := exists_window (l := l) (P := fun p y =>
      y ∈ Ioo (l p - δ₀) (l p + δ₀) ∧ |u p y| ≤ e ∧ |v p y - x p| ≤ e ∧ |f p y| ≤ c)
    (fun p => by
      have h1 := ((hu p).continuousOn.continuousAt (hmem p)).abs.eventually
        (gt_mem_nhds (show |u p (l p)| < e by rw [hu0 p, abs_zero]; exact he))
      have h2 := (((hv p).continuousOn.continuousAt (hmem p)).sub_const (x p)).abs.eventually
        (gt_mem_nhds (show |v p (l p) - x p| < e by
          rw [hv0 p, sub_self, abs_zero]; exact he))
      have h3 := ((hf p).continuousOn.continuousAt (hmem p)).abs.eventually
        (gt_mem_nhds (show |f p (l p)| < c from (Finset.single_le_sum (f := fun p => |f p (l p)|)
          (fun p _ => abs_nonneg _) (Finset.mem_univ p)).trans_lt (lt_add_one _)))
      filter_upwards [h1, h2, h3, hmem p] with y h1 h2 h3 h4
      exact ⟨h4, h1.le, h2.le, h3.le⟩)
    (show 0 < min r (min ρ (δ₀ / 2)) by positivity)
  choose θ hθ hθ1 hθ2 using fun p => exists_clock (l p) hδ
  have hwin' := fun p y => hwin p (θ p y) (hθ1 p y)
  obtain ⟨Z, hZ, hZ1, hZ2, hZ3⟩ := hspread (fun p y => u p (θ p y))
    (fun p => (hu p).comp_contDiff (hθ p) fun y => (hwin' p y).1) e he.le fun p y => (hwin' p y).2.1
  obtain ⟨D, hD, hD1, hD2, hD3⟩ := hspread (fun p y => v p (θ p y) - x p)
    (fun p => ((hv p).comp_contDiff (hθ p) fun y => (hwin' p y).1).sub contDiff_const) e he.le
    fun p y => (hwin' p y).2.2.1
  obtain ⟨F, hF, hF1, hF2, hF3⟩ := hspread (fun p y => f p (θ p y))
    (fun p => (hf p).comp_contDiff (hθ p) fun y => (hwin' p y).1) c hc0.le
    fun p y => (hwin' p y).2.2.2
  refine ⟨Z, D, F, η, δ, hη, hη1, hδ, hδr.trans ((min_le_right _ _).trans (min_le_left _ _)),
    ?_, hZ, hD, hF, fun z => (hZ1 z).trans_lt he1, fun z => ?_, fun a a' y => ?_,
    fun p y hy => ?_⟩
  · have := hδr.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  · have := mul_le_mul_of_nonneg_left (hF1 z) hη.le
    linarith [hD1 z]
  · have h1 := mul_le_mul_of_nonneg_left (hF2 a a' y) hη.le
    have h2 := mul_le_mul (hF1 (a, y)) (hZ2 a a' y) (abs_nonneg _) hKc.le
    have h3 := hD2 a a' y
    have h4 := abs_nonneg (a - a')
    have h5 := mul_le_mul_of_nonneg_right hη3 h4
    have h6 := mul_le_mul_of_nonneg_right he4 h4
    have h7 := mul_le_mul_of_nonneg_right he3 h4
    linarith
  · have hyr : |y - l p| ≤ r := hy.trans (hδr.trans (min_le_left _ _))
    exact ⟨(hZ3 p y hyr).trans (by rw [hθ2 p y hy]), (hD3 p y hyr).trans (by rw [hθ2 p y hy]),
      (hF3 p y hyr).trans (by rw [hθ2 p y hy])⟩

/-! ### The box -/

section

/-- The value of the differential of a map at the velocity of a curve. -/
theorem fderiv_apply_of_hasDerivAt {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g)
    {c : ℝ → ℝ × ℝ × ℝ} {s : ℝ} {v w : ℝ × ℝ × ℝ} (hc : HasDerivAt c v s)
    (h : HasDerivAt (fun t => g (c t)) w s) : fderiv ℝ g (c s) v = w :=
  ((hg (c s)).hasFDerivAt.comp_hasDerivAt s hc).unique h

/-- The height in a box whose bottom and top face are at the distance `δ` from those of the unit
cube. -/
def boxHeight (δ h : ℝ) : ℝ :=
  -δ + (1 + 2 * δ) * h

/-- The second coordinate in a box whose vertical lines are placed by `φ false` near the bottom
and by `φ true` near the top. -/
def boxBase (φ : Bool → ℝ → ℝ) (y s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (3 * y - 1)) * φ false s + Real.smoothTransition (3 * y - 1) * φ true s

/-- Near a face of the unit cube the second coordinate in the box is placed by the function of this
face. -/
theorem boxBase_eq (φ : Bool → ℝ → ℝ) {y δ : ℝ} {top : Bool} (hδ : δ ≤ 1 / 4)
    (hy : |y - level top| ≤ δ) (s : ℝ) : boxBase φ y s = φ top s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  unfold boxBase
  cases top
  · have h2' : y - 0 ≤ δ := h2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · have h1' : -δ ≤ y - 1 := h1
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- The second coordinate in the box is strictly increasing if both placing functions are. -/
theorem strictMono_boxBase {φ : Bool → ℝ → ℝ} (hφ : ∀ top, StrictMono (φ top)) (y : ℝ) :
    StrictMono (boxBase φ y) := by
  intro s s' hss
  have h0 := Real.smoothTransition.nonneg (3 * y - 1)
  have h1 := Real.smoothTransition.le_one (3 * y - 1)
  have h2 := hφ false hss
  have h3 := hφ true hss
  unfold boxBase
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have h4 := mul_lt_mul_of_pos_left h3 h
    have h5 := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 h1)
    linarith

/-- The box with displacements `Z`, `D` and shear `F`. -/
def boxMap (Z D F : ℝ × ℝ → ℝ) (φ : Bool → ℝ → ℝ) (η δ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (η * (2 * z.1 - 1) + Z (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2),
    boxBase φ (boxHeight δ z.2.2) z.2.1 +
        D (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2) +
      η * (2 * z.1 - 1) * F (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2),
    boxHeight δ z.2.2)

variable {Z D F : ℝ × ℝ → ℝ} {φ : Bool → ℝ → ℝ} {η δ : ℝ}

/-- The box is smooth. -/
theorem contDiff_boxMap (hZ : ContDiff ℝ ∞ Z) (hD : ContDiff ℝ ∞ D) (hF : ContDiff ℝ ∞ F)
    (hφ : ∀ top, ContDiff ℝ ∞ (φ top)) : ContDiff ℝ ∞ (boxMap Z D F φ η δ) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => boxHeight δ z.2.2 := by
    unfold boxHeight
    fun_prop
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
      Real.smoothTransition (3 * boxHeight δ z.2.2 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul h1).sub contDiff_const)
  have h3 : ∀ top, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => φ top z.2.1 := fun top =>
    (hφ top).comp (contDiff_fst.comp contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => boxBase φ (boxHeight δ z.2.2) z.2.1 :=
    ((contDiff_const.sub h2).mul (h3 false)).add (h2.mul (h3 true))
  have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => η * (2 * z.1 - 1) := by fun_prop
  exact (h5.add (hZ.comp (h4.prodMk h1))).prodMk
    (((h4.add (hD.comp (h4.prodMk h1))).add (h5.mul (hF.comp (h4.prodMk h1)))).prodMk h1)

/-- The box is injective on the unit cube if its displacements and its shear vary slowly. -/
theorem injOn_boxMap (hη : 0 < η) (hδ : 0 < δ) (hφ : ∀ top, StrictMono (φ top))
    (hL : ∀ a a' y, |D (a, y) - D (a', y)| + η * |F (a, y) - F (a', y)| +
        |F (a, y)| * |Z (a, y) - Z (a', y)| ≤ 1 / 2 * |a - a'|) :
    InjOn (boxMap Z D F φ η δ) (Icc 0 1) := by
  rintro ⟨z1, z2, z3⟩ hz ⟨w1, w2, w3⟩ hw h
  have h3 : boxHeight δ z3 = boxHeight δ w3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have h3' : z3 = w3 := by
    unfold boxHeight at h3
    nlinarith
  subst h3'
  set y := boxHeight δ z3 with hy
  set a := boxBase φ y z2 with ha
  set a' := boxBase φ y w2 with ha'
  have h1 : η * (2 * z1 - 1) + Z (a, y) = η * (2 * w1 - 1) + Z (a', y) := congrArg Prod.fst h
  have h2 : a + D (a, y) + η * (2 * z1 - 1) * F (a, y) =
      a' + D (a', y) + η * (2 * w1 - 1) * F (a', y) := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hw1 : |η * (2 * w1 - 1)| ≤ η := by
    have h4 : (0 : ℝ) ≤ w1 := hw.1.1
    have h5 : w1 ≤ 1 := hw.2.1
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨by linarith, by linarith⟩)
  have h6 : |a - a'| ≤ 1 / 2 * |a - a'| := by
    calc |a - a'| = |-(D (a, y) - D (a', y)) - η * (2 * w1 - 1) * (F (a, y) - F (a', y)) +
          F (a, y) * (Z (a, y) - Z (a', y))| :=
          congrArg _ (by linear_combination h2 - F (a, y) * h1)
      _ ≤ |D (a, y) - D (a', y)| + |η * (2 * w1 - 1)| * |F (a, y) - F (a', y)| +
          |F (a, y)| * |Z (a, y) - Z (a', y)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (F (a, y))]
        refine add_le_add_left ((abs_sub _ _).trans ?_) _
        rw [abs_neg, abs_mul]
      _ ≤ _ := le_trans (add_le_add_left (add_le_add_right
          (mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)) _) _) (hL a a' y)
  have h7 : a = a' := by
    have := abs_nonneg (a - a')
    exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
  rw [h7] at h1
  have h8 : z1 = w1 := by nlinarith
  rw [h8, (strictMono_boxBase hφ y).injective h7]

/-- The derivative of the box in its first direction. -/
theorem hasDerivAt_boxMap_fst (Z D F : ℝ × ℝ → ℝ) (φ : Bool → ℝ → ℝ) (η δ : ℝ)
    (z : ℝ × ℝ × ℝ) : HasDerivAt (fun t => boxMap Z D F φ η δ (t, z.2))
      ((2 * η) • (1, F (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2), 0)) z.1 := by
  have h : HasDerivAt (fun t : ℝ => η * (2 * t - 1)) (2 * η) z.1 := by
    have := (((hasDerivAt_id z.1).const_mul 2).sub_const 1).const_mul η
    simpa [mul_comm] using this
  have h1 := (h.add_const (Z (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2))).prodMk
    (((h.mul_const (F (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2))).const_add
      (boxBase φ (boxHeight δ z.2.2) z.2.1 +
        D (boxBase φ (boxHeight δ z.2.2) z.2.1, boxHeight δ z.2.2))).prodMk
      (hasDerivAt_const z.1 (boxHeight δ z.2.2)))
  simpa [boxMap] using h1

/-- The box preserves orientation if its displacements and its shear vary slowly. -/
theorem det3_boxMap_pos (hη : 0 < η) (hδ : 0 < δ) (hZ : ContDiff ℝ ∞ Z) (hD : ContDiff ℝ ∞ D)
    (hF : ContDiff ℝ ∞ F) (hφ : ∀ top, ContDiff ℝ ∞ (φ top)) (hφ' : ∀ top t, 0 < deriv (φ top) t)
    (hL : ∀ a a' y, |D (a, y) - D (a', y)| + η * |F (a, y) - F (a', y)| +
        |F (a, y)| * |Z (a, y) - Z (a', y)| ≤ 1 / 2 * |a - a'|) {z : ℝ × ℝ × ℝ}
    (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    0 < det3 (fderiv ℝ (boxMap Z D F φ η δ) z (1, 0, 0)) (fderiv ℝ (boxMap Z D F φ η δ) z (0, 1, 0))
      (fderiv ℝ (boxMap Z D F φ η δ) z (0, 0, 1)) := by
  have hg : Differentiable ℝ (boxMap Z D F φ η δ) :=
    (contDiff_boxMap hZ hD hF hφ).differentiable (by simp)
  obtain ⟨z1, z2, z3⟩ := z
  set y := boxHeight δ z3 with hy
  set a := boxBase φ y z2 with ha
  set N := η * (2 * z1 - 1) with hN
  have hN1 : |N| ≤ η := by
    rw [hN, abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  -- the first column
  have h1 : fderiv ℝ (boxMap Z D F φ η δ) (z1, z2, z3) (1, 0, 0) = (2 * η) • (1, F (a, y), 0) :=
    fderiv_apply_of_hasDerivAt hg (c := fun t => (t, z2, z3))
      ((hasDerivAt_id z1).prodMk (hasDerivAt_const z1 (z2, z3)))
      (hasDerivAt_boxMap_fst Z D F φ η δ (z1, z2, z3))
  -- the second column
  have hpart : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ G →
      HasDerivAt (fun s => G (s, y)) (deriv (fun s => G (s, y)) a) a := fun hG =>
    ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) a).hasDerivAt
  obtain ⟨m, hm, hm'⟩ : ∃ m > 0, HasDerivAt (boxBase φ y) m z2 := by
    have h0 := Real.smoothTransition.nonneg (3 * y - 1)
    have h1 := Real.smoothTransition.le_one (3 * y - 1)
    have hd : ∀ top, HasDerivAt (φ top) (deriv (φ top) z2) z2 := fun top =>
      ((hφ top).differentiable (by simp) z2).hasDerivAt
    refine ⟨_, ?_, ((hd false).const_mul _).add ((hd true).const_mul _)⟩
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith [hφ' false z2]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (hφ' false z2).le)
        (mul_pos h (hφ' true z2))
  have h2 : fderiv ℝ (boxMap Z D F φ η δ) (z1, z2, z3) (0, 1, 0) =
      (deriv (fun s => Z (s, y)) a * m, m + deriv (fun s => D (s, y)) a * m +
        N * (deriv (fun s => F (s, y)) a * m), 0) := by
    refine fderiv_apply_of_hasDerivAt hg (c := fun t => (z1, t, z3))
      ((hasDerivAt_const z2 z1).prodMk ((hasDerivAt_id z2).prodMk (hasDerivAt_const z2 z3))) ?_
    have hc : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ G →
        HasDerivAt (fun s => G (boxBase φ y s, y)) (deriv (fun s => G (s, y)) a * m) z2 :=
      fun {G} hG => HasDerivAt.comp (h₂ := fun s => G (s, y)) z2 (hpart hG) hm'
    exact ((hc hZ).const_add N).prodMk (((hm'.add (hc hD)).add ((hc hF).const_mul N)).prodMk
      (hasDerivAt_const z2 y))
  -- the third column
  have h3 : (fderiv ℝ (boxMap Z D F φ η δ) (z1, z2, z3) (0, 0, 1)).2.2 = 1 + 2 * δ := by
    have hc : HasDerivAt (fun t : ℝ => (z1, z2, t)) (0, 0, 1) z3 :=
      (hasDerivAt_const z3 z1).prodMk ((hasDerivAt_const z3 z2).prodMk (hasDerivAt_id z3))
    have h4 := (hg (z1, z2, z3)).hasFDerivAt.snd.snd.comp_hasDerivAt z3 hc
    have h5 : HasDerivAt (boxHeight δ) (1 + 2 * δ) z3 :=
      (((hasDerivAt_id z3).const_mul (1 + 2 * δ)).const_add (-δ)).congr_deriv (mul_one _)
    exact h4.unique h5
  -- the slope of the second column
  have hk : |deriv (fun s => D (s, y)) a + N * deriv (fun s => F (s, y)) a -
      F (a, y) * deriv (fun s => Z (s, y)) a| ≤ 1 / 2 := by
    have hder := (((hpart hD).add ((hpart hF).const_mul N)).sub ((hpart hZ).const_mul (F (a, y))))
    refine hder.le_of_lip' (by norm_num) (Eventually.of_forall fun a' => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm a' a]
    calc _ = |-(D (a, y) - D (a', y)) - N * (F (a, y) - F (a', y)) +
          F (a, y) * (Z (a, y) - Z (a', y))| := congrArg _ (by simp; ring)
      _ ≤ |D (a, y) - D (a', y)| + |N| * |F (a, y) - F (a', y)| +
          |F (a, y)| * |Z (a, y) - Z (a', y)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (F (a, y))]
        refine add_le_add_left ((abs_sub _ _).trans ?_) _
        rw [abs_neg, abs_mul]
      _ ≤ _ := le_trans (add_le_add_left (add_le_add_right
          (mul_le_mul_of_nonneg_right hN1 (abs_nonneg _)) _) _) (hL a a' y)
  rw [h1, h2]
  set w := fderiv ℝ (boxMap Z D F φ η δ) (z1, z2, z3) (0, 0, 1)
  have h6 : det3 ((2 * η) • ((1 : ℝ), F (a, y), (0 : ℝ)))
      (deriv (fun s => Z (s, y)) a * m, m + deriv (fun s => D (s, y)) a * m +
        N * (deriv (fun s => F (s, y)) a * m), 0) w =
      2 * η * m * (1 + (deriv (fun s => D (s, y)) a + N * deriv (fun s => F (s, y)) a -
        F (a, y) * deriv (fun s => Z (s, y)) a)) * w.2.2 := by
    simp only [det3, Prod.smul_mk, smul_eq_mul]
    ring
  rw [h6, h3]
  have := (abs_le.1 hk).1
  exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)

/-- Where both placing functions have the same value, the second coordinate in the box has it at
every height. -/
theorem boxBase_of_eq {c s : ℝ} (h : ∀ top, φ top s = c) (y : ℝ) : boxBase φ y s = c := by
  unfold boxBase
  rw [h, h]
  ring

/-- The flat unit square lies in the image of the open cube. -/
theorem exists_boxMap_eq (hη : 0 < η) (hδ : 0 < δ) (hZ : ContDiff ℝ ∞ Z) (hD : ContDiff ℝ ∞ D)
    (hF : ContDiff ℝ ∞ F) (hφ : ∀ top, ContDiff ℝ ∞ (φ top)) {m ρ : ℝ} (hρ : ρ < m)
    (h0 : ∀ top, φ top 0 = -m) (h1 : ∀ top, φ top 1 = 1 + m) (hZη : ∀ z, |Z z| < η)
    (hDF : ∀ z, |D z| + η * |F z| ≤ ρ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ z ∈ openCube, boxMap Z D F φ η δ z = (0, q.1, q.2) := by
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
  set h := (q.2 + δ) / (1 + 2 * δ) with hh
  have hδ' : 0 < 1 + 2 * δ := by linarith
  have hy : boxHeight δ h = q.2 := by
    rw [boxHeight, hh, mul_div_cancel₀ _ hδ'.ne']
    ring
  set X := boxBase φ q.2 with hX
  have hXc : Continuous X := by
    have := fun top => (hφ top).continuous
    rw [hX]
    unfold boxBase
    fun_prop
  have hsmall : ∀ z, |D z - Z z * F z| ≤ ρ := by
    intro z
    refine (abs_sub _ _).trans (le_trans (add_le_add_right ?_ _) (hDF z))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hZη z).le (abs_nonneg _)
  set k : ℝ → ℝ := fun s => X s + (D (X s, q.2) - Z (X s, q.2) * F (X s, q.2)) with hk
  have hkc : Continuous k := by
    have h3 : Continuous fun s => (X s, q.2) := hXc.prodMk continuous_const
    exact hXc.add ((hD.continuous.comp h3).sub
      ((hZ.continuous.comp h3).mul (hF.continuous.comp h3)))
  have hk0 : k 0 < 0 := by
    have h3 : X 0 = -m := boxBase_of_eq h0 _
    have h4 := (abs_le.1 (hsmall (X 0, q.2))).2
    simp only [hk]
    linarith
  have hk1 : 1 < k 1 := by
    have h3 : X 1 = 1 + m := boxBase_of_eq h1 _
    have h4 := (abs_le.1 (hsmall (X 1, q.2))).1
    simp only [hk]
    linarith
  obtain ⟨s, hs, hks⟩ := intermediate_value_Icc zero_le_one hkc.continuousOn
    ⟨hk0.le.trans hq1, hq2.trans hk1.le⟩
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => ?_
    rw [← h] at hks
    linarith
  have hs1 : s < 1 := by
    refine lt_of_le_of_ne hs.2 fun h => ?_
    rw [h] at hks
    linarith
  obtain ⟨hz1, hz2⟩ := abs_lt.1 (hZη (X s, q.2))
  refine ⟨((1 - Z (X s, q.2) / η) / 2, s, h), ⟨⟨⟨?_, ?_⟩, hs0, hs1⟩, ?_, ?_⟩, ?_⟩
  · have : Z (X s, q.2) / η < 1 := (div_lt_one hη).2 hz2
    show 0 < (1 - Z (X s, q.2) / η) / 2
    linarith
  · have : -1 < Z (X s, q.2) / η := (lt_div_iff₀ hη).2 (by linarith)
    show (1 - Z (X s, q.2) / η) / 2 < 1
    linarith
  · exact div_pos (by linarith) hδ'
  · exact (div_lt_one hδ').2 (by linarith)
  · have hN : η * (2 * ((1 - Z (X s, q.2) / η) / 2) - 1) = -Z (X s, q.2) := by
      field_simp
      ring
    simp only [boxMap, hy]
    rw [hN]
    refine Prod.ext (neg_add_cancel _) (Prod.ext ?_ rfl)
    show X s + D (X s, q.2) + -Z (X s, q.2) * F (X s, q.2) = q.1
    rw [← hks]
    simp only [hk]
    ring

/-- **A box round a flat square with legs.** Curves leave the flat unit square `{0} × [0, 1]²` of
space through its two sides of constant height, the `i`-th curve of the side `top` being the graph
over the height of the functions `u top i`, `v top i`, with a vector `(1, f top i, 0)` along it.
There is a thin smooth box round the square in which the curves are vertical lines through given
points, and the vectors the first coordinate direction. -/
theorem exists_box {n : Bool → ℕ} {a x : ∀ top, Fin (n top) → ℝ} (ha : ∀ top, StrictMono (a top))
    (ha1 : ∀ top i, a top i ∈ Ioo (0 : ℝ) 1) (hx : ∀ top, StrictMono (x top))
    (hx1 : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {u v f : ∀ top, Fin (n top) → ℝ → ℝ}
    (hu : ∀ top i, ContDiffOn ℝ ∞ (u top i) (Ioo (level top - δ₀) (level top + δ₀)))
    (hv : ∀ top i, ContDiffOn ℝ ∞ (v top i) (Ioo (level top - δ₀) (level top + δ₀)))
    (hf : ∀ top i, ContDiffOn ℝ ∞ (f top i) (Ioo (level top - δ₀) (level top + δ₀)))
    (hu0 : ∀ top i, u top i (level top) = 0) (hv0 : ∀ top i, v top i (level top) = a top i)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ ρ ∧ δ < δ₀ ∧ ContDiff ℝ ∞ g ∧
      InjOn g (Icc 0 1) ∧ (∀ z ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ g z (1, 0, 0))
        (fderiv ℝ g z (0, 1, 0)) (fderiv ℝ g z (0, 0, 1))) ∧
      (∀ z, (g z).2.2 = boxHeight δ z.2.2) ∧
      (∀ z ∈ Icc (0 : ℝ × ℝ × ℝ) 1, |(g z).1| ≤ ρ ∧ (g z).2.1 ∈ Icc (-ρ) (1 + ρ)) ∧
      (∀ q ∈ unitSquare, ∃ z ∈ openCube, g z = (0, q.1, q.2)) ∧
      ∀ top i h, |boxHeight δ h - level top| ≤ δ →
        g (1 / 2, x top i, h) =
            (u top i (boxHeight δ h), v top i (boxHeight δ h), boxHeight δ h) ∧
          ∃ c > 0, fderiv ℝ g (1 / 2, x top i, h) (1, 0, 0) =
            (c : ℝ) • (1, f top i (boxHeight δ h), 0) := by
  set ρ' := min (ρ / 4) (1 / 4) with hρ'
  have hρ0 : 0 < ρ' := by positivity
  have hρ1 : ρ' ≤ ρ / 4 := min_le_left _ _
  have hρ2 : ρ' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Z, D, F, η, δ, hη, hη1, hδ, hδ1, hδ2, hZ, hD, hF, hZη, hDF, hL, hval⟩ :=
    exists_straightener (ι := Σ top, Fin (n top)) (x := fun p => a p.1 p.2)
      (l := fun p => level p.1) (by
        rintro ⟨top, i⟩ ⟨top', i'⟩ h
        obtain rfl : top = top' := by
          have h2 : level top = level top' := congrArg Prod.snd h
          cases top <;> cases top' <;> first | rfl | norm_num [level] at h2
        rw [(ha top).injective (show a top i = a top i' from congrArg Prod.fst h)])
      hδ₀ (u := fun p => u p.1 p.2) (v := fun p => v p.1 p.2) (f := fun p => f p.1 p.2)
      (fun p => hu _ _) (fun p => hv _ _) (fun p => hf _ _) (fun p => hu0 _ _) (fun p => hv0 _ _)
      hρ0
  choose φ hφ hφ' h0 h1 hφx using fun top =>
    exists_increasing (hx top) (hx1 top) (ha top) (ha1 top) (mul_pos two_pos hρ0)
  have hmono : ∀ top, StrictMono (φ top) := fun top => strictMono_of_deriv_pos (hφ' top)
  refine ⟨boxMap Z D F φ η δ, δ, hδ, by linarith, hδ2, contDiff_boxMap hZ hD hF hφ,
    injOn_boxMap hη hδ hmono hL, fun z hz => det3_boxMap_pos hη hδ hZ hD hF hφ hφ' hL
      ⟨hz.1.1, hz.2.1⟩, fun z => rfl, fun z hz => ?_,
    fun q hq => exists_boxMap_eq hη hδ hZ hD hF hφ (by linarith) h0 h1 hZη hDF hq,
    fun top i h hh => ?_⟩
  · have hN : |η * (2 * z.1 - 1)| ≤ η := by
      have h2 : (0 : ℝ) ≤ z.1 := hz.1.1
      have h3 : z.1 ≤ 1 := hz.2.1
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨by linarith, by linarith⟩)
    set y := boxHeight δ z.2.2 with hy
    have hX0 : -(2 * ρ') ≤ boxBase φ y z.2.1 :=
      (boxBase_of_eq h0 y).ge.trans ((strictMono_boxBase hmono y).monotone hz.1.2.1)
    have hX1 : boxBase φ y z.2.1 ≤ 1 + 2 * ρ' :=
      ((strictMono_boxBase hmono y).monotone hz.2.2.1).trans (boxBase_of_eq h1 y).le
    set p := (boxBase φ y z.2.1, y) with hp
    have hDN : |D p + η * (2 * z.1 - 1) * F p| ≤ ρ' := by
      refine (abs_add_le _ _).trans (le_trans (add_le_add_right ?_ _) (hDF p))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
    refine ⟨?_, ?_⟩
    · exact (abs_add_le _ _).trans (by linarith [(hZη p).le])
    · show boxBase φ y z.2.1 + D p + η * (2 * z.1 - 1) * F p ∈ Icc (-ρ) (1 + ρ)
      constructor <;> linarith [(abs_le.1 hDN).1, (abs_le.1 hDN).2]
  · have hX : boxBase φ (boxHeight δ h) (x top i) = a top i :=
      (boxBase_eq φ (hδ1.trans hρ2) hh _).trans (hφx top i)
    obtain ⟨h2, h3, h4⟩ := hval ⟨top, i⟩ (boxHeight δ h) hh
    refine ⟨?_, 2 * η, by positivity, ?_⟩
    · simp only [boxMap, hX]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show η * (2 * (1 / 2) - 1) + Z (a top i, boxHeight δ h) = _
        rw [h2]
        ring
      · show a top i + D (a top i, boxHeight δ h) +
          η * (2 * (1 / 2) - 1) * F (a top i, boxHeight δ h) = _
        rw [h3]
        ring
    · have h5 := fderiv_apply_of_hasDerivAt ((contDiff_boxMap hZ hD hF hφ).differentiable (by simp))
        (c := fun t => (t, x top i, h)) (s := 1 / 2)
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (x top i, h)))
        (hasDerivAt_boxMap_fst Z D F φ η δ (1 / 2, x top i, h))
      rw [hX, h4] at h5
      exact h5

end

end FurtherNotions.CouponCube

end
