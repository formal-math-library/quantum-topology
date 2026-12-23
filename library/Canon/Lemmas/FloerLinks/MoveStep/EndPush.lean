/-
A push that makes a curve cross a round sphere transversally.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Push
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Making the end of an arc transversal

A curve enters a round ball at the time `a`, outside before and inside after, but perhaps tangent
to the sphere, with any degree of contact.  A small push along the normal there, switched on in a
short interval of time before `a` in which the curve approaches the sphere, pulls a little more
into the ball: then the curve enters once, transversally, shortly before `a`, and everything that
was in the ball stays in it.

## Main results

* `FloerLinks.MoveStep.exists_endPush`.
-/

noncomputable section

open Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace FloerLinks.MoveStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square of the distance from a centre less that of a radius. -/
def sqGap (c : E) (r : ℝ) (y : E) : ℝ := ‖y - c‖ ^ 2 - r ^ 2

omit [InnerProductSpace ℝ E] in
/-- The gap is negative exactly in the open ball. -/
theorem sqGap_neg_iff {c : E} {r : ℝ} (hr : 0 ≤ r) {y : E} : sqGap c r y < 0 ↔ y ∈ ball c r := by
  rw [sqGap, sub_neg, mem_ball, dist_eq_norm, pow_lt_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]

omit [InnerProductSpace ℝ E] in
/-- The gap is not positive exactly in the closed ball. -/
theorem sqGap_nonpos_iff {c : E} {r : ℝ} (hr : 0 ≤ r) {y : E} :
    sqGap c r y ≤ 0 ↔ y ∈ closedBall c r := by
  rw [sqGap, sub_nonpos, mem_closedBall, dist_eq_norm,
    pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]

omit [InnerProductSpace ℝ E] in
/-- The gap is positive exactly outside the closed ball. -/
theorem sqGap_pos_iff {c : E} {r : ℝ} (hr : 0 ≤ r) {y : E} :
    0 < sqGap c r y ↔ r < dist y c := by
  rw [← not_le, sqGap_nonpos_iff hr, mem_closedBall, not_le]

/-- The gap after moving back along a vector of length one. -/
theorem sqGap_sub_smul (c : E) (r : ℝ) {n : E} (hn : ‖n‖ = 1) (y : E) (s : ℝ) :
    sqGap c r (y - s • n) = sqGap c r y - 2 * s * ⟪y - c, n⟫ + s ^ 2 := by
  rw [sqGap, sqGap, show y - s • n - c = y - c - s • n by abel, norm_sub_sq_real, norm_smul, hn,
    Real.norm_eq_abs, mul_one, sq_abs, real_inner_smul_right]
  ring

/-- The derivative of the gap along a curve moving back along a fixed unit vector. -/
theorem hasDerivAt_sqGap_sub_smul (c : E) (r : ℝ) {n : E} (hn : ‖n‖ = 1) {γ : ℝ → E} {γ' : E}
    {Z : ℝ → ℝ} {Z' u : ℝ} (hγ : HasDerivAt γ γ' u) (hZ : HasDerivAt Z Z' u) :
    HasDerivAt (fun t => sqGap c r (γ t - Z t • n))
      (2 * ⟪γ u - c, γ'⟫ - 2 * Z' * (⟪γ u - c, n⟫ - Z u) - 2 * Z u * ⟪γ', n⟫) u := by
  have h : HasDerivAt (fun t => γ t - Z t • n - c) (γ' - Z' • n) u :=
    (hγ.sub (hZ.smul_const n)).sub_const c
  refine (h.norm_sq.sub_const _).congr_deriv ?_
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, real_inner_comm γ' n]
  ring

/-- A continuous function that is positive up to a time, negative from a later one on and falls in
between changes its sign once. -/
theorem exists_root_of_drop {G : ℝ → ℝ} (hG : Continuous G) {A s₀ s₁ B : ℝ} (hA : A ≤ s₀)
    (hB : s₁ ≤ B) (hs : s₀ ≤ s₁) (hpos : ∀ u ∈ Icc A s₀, 0 < G u)
    (hneg : ∀ u ∈ Icc s₁ B, G u < 0) (hanti : StrictAntiOn G (Icc s₀ s₁)) :
    ∃ a' ∈ Icc s₀ s₁, ∀ u ∈ Icc A B, (G u ≤ 0 ↔ a' ≤ u) ∧ (G u < 0 ↔ a' < u) := by
  obtain ⟨a', ha', h0⟩ := intermediate_value_Icc' hs hG.continuousOn
    ⟨(hneg s₁ ⟨le_rfl, hB⟩).le, (hpos s₀ ⟨hA, le_rfl⟩).le⟩
  have h₀ : s₀ < a' := ha'.1.lt_of_ne fun e => (hpos s₀ ⟨hA, le_rfl⟩).ne' (by rw [e, h0])
  have h₁ : a' < s₁ := ha'.2.lt_of_ne fun e => (hneg s₁ ⟨le_rfl, hB⟩).ne (by rw [← e, h0])
  refine ⟨a', ha', fun u hu => ?_⟩
  rcases le_or_gt u s₀ with h | h
  · have hp := hpos u ⟨hu.1, h⟩
    exact ⟨iff_of_false hp.not_ge (by linarith), iff_of_false hp.le.not_gt (by linarith)⟩
  rcases le_or_gt s₁ u with h' | h'
  · have hn := hneg u ⟨h', hu.2⟩
    exact ⟨iff_of_true hn.le (by linarith), iff_of_true hn (by linarith)⟩
  · have hm : u ∈ Icc s₀ s₁ := ⟨h.le, h'.le⟩
    rw [← h0]
    exact ⟨hanti.le_iff_ge hm ha', hanti.lt_iff_gt hm ha'⟩

/-- Near the time `a` the curve is near its point there and its velocity near that there. -/
theorem exists_long_interval {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {a δ₀ e : ℝ} (hδ₀ : 0 < δ₀)
    (he : 0 < e) {n : E} (hreg : deriv γ a ≠ 0) (hvn : ⟪deriv γ a, n⟫ = 0) :
    ∃ δ₁ > 0, ∀ u, |u - a| ≤ δ₁ → u ∈ Icc (a - δ₀) (a + δ₀) ∧ dist (γ u) (γ a) < e ∧
      0 < ⟪deriv γ u, deriv γ a⟫ ∧ |⟪deriv γ u, n⟫| < 1 := by
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have h1 : ∀ᶠ u in 𝓝 a, u ∈ Icc (a - δ₀) (a + δ₀) ∧ dist (γ u) (γ a) < e ∧
      0 < ⟪deriv γ u, deriv γ a⟫ ∧ |⟪deriv γ u, n⟫| < 1 :=
    Filter.Eventually.and
      (Icc_mem_nhds (show a - δ₀ < a by linarith) (show a < a + δ₀ by linarith)) <|
      ((hγ.continuous.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using he)).and <|
      (continuousAt_const.eventually_lt (hγ'.inner continuous_const).continuousAt
        (real_inner_self_pos.2 hreg)).and <|
      (hγ'.inner continuous_const).abs.continuousAt.eventually_lt continuousAt_const
        (by simp [hvn])
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨d / 2, by linarith, fun u hu => hd' (by rw [Real.dist_eq]; linarith)⟩

/-- A step along `v` times a bump varies slowly along a vector at right angles to `v`. -/
theorem neg_one_lt_fderiv_stepBump {n v p : E} (hn : ‖n‖ = 1) (hnv : ⟪n, v⟫ = 0) {M C : ℝ}
    (hM : 0 < M) (χ : ContDiffBump p) (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) (hMC : M * C < 1) (s τ : ℝ)
    (x : E) : -1 < fderiv ℝ
      (fun x => M * Real.smoothTransition ((⟪x - p, v⟫ - s) / τ) * χ x) x n := by
  let S : E → ℝ := fun x => Real.smoothTransition ((⟪x - p, v⟫ - s) / τ)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).sub contDiff_const).div_const _)
  have hSn : fderiv ℝ S x n = 0 := by
    have hline : (fun l : ℝ => S (x + l • n)) = fun _ => S x := by
      funext l
      simp only [S]
      rw [show x + l • n - p = x - p + l • n by abel, inner_add_left, real_inner_smul_left, hnv,
        mul_zero, add_zero]
    have hd : HasDerivAt (fun l : ℝ => S (x + l • n)) (fderiv ℝ S x n) 0 := by
      refine HasFDerivAt.comp_hasDerivAt_of_eq 0 (hS.differentiable (by simp) x).hasFDerivAt
        ?_ (by simp)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
    rw [hline] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hd : HasFDerivAt (fun x => M * S x * χ x)
      ((M * S x) • fderiv ℝ χ x + χ x • (M • fderiv ℝ S x)) x :=
    ((hS.differentiable (by simp) x).hasFDerivAt.const_mul M).mul
      ((χ.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, hSn, smul_eq_mul, mul_zero, add_zero]
  have h1 : |fderiv ℝ χ x n| ≤ C := by
    refine ((fderiv ℝ χ x).le_opNorm n).trans ?_
    rw [hn, mul_one]
    exact hC x
  have h2 : M * S x * |fderiv ℝ χ x n| ≤ M * C :=
    mul_le_mul (mul_le_of_le_one_right hM.le (Real.smoothTransition.le_one _)) h1
      (abs_nonneg _) hM.le
  have h3 : 0 ≤ M * S x := mul_nonneg hM.le (Real.smoothTransition.nonneg _)
  nlinarith [neg_abs_le (fderiv ℝ χ x n)]

variable [FiniteDimensional ℝ E]

/-- **The end push.** -/
theorem exists_endPush {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {c : E} {r a δ₀ ρ μ : ℝ} (hr : 0 < r)
    (hδ₀ : 0 < δ₀) (hρ : 0 < ρ) (hμ : 0 < μ) (hon : dist (γ a) c = r) (hreg : deriv γ a ≠ 0)
    (htan : ⟪γ a - c, deriv γ a⟫ = 0) (hbefore : ∀ u ∈ Ico (a - δ₀) a, r < dist (γ u) c)
    (hafter : ∀ u ∈ Ioc a (a + δ₀), dist (γ u) c < r)
    (hmono : ∀ u, |u - a| ≤ δ₀ → 0 < ⟪deriv γ u, deriv γ a⟫) :
    ∃ (P : PushData E) (a' : ℝ), a - δ₀ < a' ∧ a' < a ∧
      (∀ x, P.dist x ≠ 0 → dist x (γ a) < ρ) ∧
      (∀ y, dist ((P.homeo 1).symm y) y ≤ μ) ∧
      (∀ y ∈ closedBall c r, (P.homeo 1).symm y ∈ closedBall c r) ∧
      (∀ y ∈ ball c r, (P.homeo 1).symm y ∈ ball c r) ∧
      (∀ u ∈ Icc (a - δ₀) (a + δ₀),
        (dist ((P.homeo 1).symm (γ u)) c ≤ r ↔ a' ≤ u) ∧
        (dist ((P.homeo 1).symm (γ u)) c < r ↔ a' < u)) ∧
      ⟪(P.homeo 1).symm (γ a') - c, deriv (fun t => (P.homeo 1).symm (γ t)) a'⟫ < 0 := by
  set p := γ a
  set v := deriv γ a with hv
  set n : E := r⁻¹ • (p - c)
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, hon, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have hvn : ⟪v, n⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, htan, mul_zero]
  have hnv : ⟪n, v⟫ = 0 := by rw [real_inner_comm, hvn]
  have hpn : ⟪p - c, n⟫ = r := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hon]
    field_simp
  -- the ball in which the push lives
  set ε := min ρ (r / 4)
  have hε : 0 < ε := lt_min hρ (by linarith)
  have hnear : ∀ x, dist x p ≤ ε → 3 * r / 4 ≤ ⟪x - c, n⟫ := fun x hx => by
    have h := (abs_real_inner_le_norm (x - p) n).trans_eq (by rw [hn, mul_one, ← dist_eq_norm])
    rw [show x - c = x - p + (p - c) by abel, inner_add_left, hpn]
    linarith [(abs_le.1 h).1, min_le_right ρ (r / 4)]
  let χ : ContDiffBump p := ⟨ε / 2, ε, by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p)
  let q : ℝ → ℝ := fun u => sqGap c r (γ u)
  have hqd : ∀ u, HasDerivAt q (2 * ⟪γ u - c, deriv γ u⟫) u := fun u =>
    ((((hγ.differentiable (by simp) u).hasDerivAt).sub_const c).norm_sq.sub_const _)
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun u => (hqd u).continuousAt
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hq' : Continuous fun u => 2 * ⟪γ u - c, deriv γ u⟫ :=
    continuous_const.mul ((hγ.continuous.sub continuous_const).inner hγ')
  have hqa : q a = 0 := by
    show sqGap c r p = 0
    rw [sqGap, ← dist_eq_norm, hon, sub_self]
  -- the long interval
  obtain ⟨δ₁, hδ₁, hev⟩ := exists_long_interval hγ (a := a) hδ₀ (show (0 : ℝ) < ε / 4 by linarith)
    hreg hvn
  -- the short interval
  set B := min (min μ (ε / 4)) (1 / (C + 1))
  have hB : 0 < B := lt_min (lt_min hμ (by linarith)) (by positivity)
  obtain ⟨δ, hδ, hδ₁', hδr, hsmall⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ r / 16 ∧
      ∀ u, |u - a| ≤ δ → |q u| < r * B / 2 := by
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 ((hqc.abs.continuousAt (x := a)
      ).eventually_lt continuousAt_const (show |q a| < r * B / 2 by rw [hqa, abs_zero]; positivity))
    refine ⟨min (d / 2) (min δ₁ (r / 16)), lt_min (by linarith) (lt_min hδ₁ (by linarith)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun u hu => hd' (by rw [Real.dist_eq]; linarith [min_le_left (d / 2) (min δ₁ (r / 16))])⟩
  obtain ⟨u₁, hu₁, hmax⟩ := (isCompact_Icc (a := a - δ) (b := a)).exists_isMaxOn
    (nonempty_Icc.2 (by linarith)) hqc.continuousOn
  set Q := q u₁
  have hQ : 0 < Q := by
    refine lt_of_lt_of_le ?_ (hmax (show a - δ ∈ Icc (a - δ) a from ⟨le_rfl, by linarith⟩))
    refine (sqGap_pos_iff hr.le).2 (hbefore _ ⟨?_, by linarith⟩)
    exact (hev (a - δ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδ₁')).1.1
  have hu₁a : u₁ < a := hu₁.2.lt_of_ne fun e => by simp [Q, e, hqa] at hQ
  set M := 2 * Q / r with hMQ
  have hM : 0 < M := by positivity
  have hMB : M < B := by
    have h := hsmall u₁ (abs_le.2 ⟨by linarith [hu₁.1], by linarith⟩)
    rw [abs_of_pos hQ] at h
    rw [hMQ, div_lt_iff₀ hr]
    linarith
  have hMμ : M ≤ μ := by linarith [min_le_left (min μ (ε / 4)) (1 / (C + 1)), min_le_left μ (ε / 4)]
  have hMε : M ≤ ε / 4 := by
    linarith [min_le_left (min μ (ε / 4)) (1 / (C + 1)), min_le_right μ (ε / 4)]
  have hMC : M * C < 1 := by
    have h := mul_le_mul_of_nonneg_right (hMB.le.trans (min_le_right _ _)) (by linarith : 0 ≤ C + 1)
    rw [one_div, inv_mul_cancel₀ (by linarith : C + 1 ≠ 0)] at h
    nlinarith
  -- a time at which the curve comes nearer quickly
  obtain ⟨u₀, hu₀, hslope⟩ := exists_hasDerivAt_eq_slope q _ hu₁a hqc.continuousOn fun u _ => hqd u
  have hu₀q : 2 * ⟪γ u₀ - c, deriv γ u₀⟫ < -Q / (2 * δ) := by
    rw [hslope, hqa, zero_sub, neg_div, neg_div]
    have h1 : Q / δ ≤ Q / (a - u₁) :=
      div_le_div_of_nonneg_left hQ.le (by linarith) (by linarith [hu₁.1])
    have h2 : Q / (2 * δ) < Q / δ := by
      rw [div_lt_div_iff₀ (by linarith) hδ]; nlinarith
    linarith
  obtain ⟨η, hη, hwin⟩ : ∃ η > 0, ∀ u, |u - u₀| ≤ η →
      u ∈ Ioo (a - δ) a ∧ 2 * ⟪γ u - c, deriv γ u⟫ < -Q / (2 * δ) := by
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1
      (Filter.Eventually.and (Ioo_mem_nhds (show a - δ < u₀ by linarith [hu₁.1, hu₀.1]) hu₀.2)
        (hq'.continuousAt.eventually_lt continuousAt_const hu₀q))
    exact ⟨d / 2, by linarith, fun u hu => hd' (by rw [Real.dist_eq]; linarith)⟩
  set s₀ := u₀ - η
  set s₁ := u₀ + η
  have hs₀ := (hwin s₀ (by simp [s₀, abs_of_pos hη])).1
  have hs₁ := (hwin s₁ (by simp [s₁, abs_of_pos hη])).1
  have hlong : ∀ u ∈ Icc (a - δ) (a + δ), |u - a| ≤ δ₁ := fun u hu =>
    (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩ : |u - a| ≤ δ).trans hδ₁'
  let σ : E → ℝ := fun x => ⟪x - p, v⟫
  have hσs : ContDiff ℝ ∞ σ := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hσd : ∀ u, HasDerivAt (fun t => σ (γ t)) ⟪deriv γ u, v⟫ u := fun u => by
    have h := ((hγ.differentiable (by simp) u).hasDerivAt.sub_const p).inner ℝ
      (hasDerivAt_const u v)
    simpa using h
  have hσm : StrictMonoOn (fun t => σ (γ t)) (Icc (a - δ) (a + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u _ => (hσd u).continuousAt.continuousWithinAt)
      fun u hu => by
        rw [(hσd u).deriv]
        exact (hev u (hlong u (interior_subset hu))).2.2.1
  set τ := σ (γ s₁) - σ (γ s₀)
  have hτ : 0 < τ := sub_pos.2 (hσm ⟨hs₀.1.le, by linarith [hs₀.2]⟩ ⟨hs₁.1.le, by linarith [hs₁.2]⟩
    (by simp only [s₀, s₁]; linarith))
  let Sx : E → ℝ := fun x => Real.smoothTransition ((σ x - σ (γ s₀)) / τ)
  let f : E → ℝ := fun x => M * Sx x * χ x
  have hSs : ContDiff ℝ ∞ Sx :=
    Real.smoothTransition.contDiff.comp ((hσs.sub contDiff_const).div_const _)
  have hfs : ContDiff ℝ ∞ f := (contDiff_const.mul hSs).mul χ.contDiff
  have hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ M := fun x => by
    refine ⟨mul_nonneg (mul_nonneg hM.le (Real.smoothTransition.nonneg _)) χ.nonneg, ?_⟩
    refine (mul_le_of_le_one_right (mul_nonneg hM.le (Real.smoothTransition.nonneg _))
      χ.le_one).trans (mul_le_of_le_one_right hM.le (Real.smoothTransition.le_one _))
  have hfn : ∀ x, -1 < fderiv ℝ f x n :=
    neg_one_lt_fderiv_stepBump hn hnv hM χ hC hMC (σ (γ s₀)) τ
  let P : PushData E := ⟨f, n, M, hfs, fun x => by
    rw [abs_of_nonneg (hf0 x).1]; exact (hf0 x).2, hfn⟩
  have hsupp : ∀ x, f x ≠ 0 → dist x p < ε := fun x hx => by
    by_contra h
    exact hx (by simp [f, χ.zero_of_le_dist (not_lt.1 h)])
  set k := (P.homeo 1).symm
  have hk : ∀ y, k y = y - f (k y) • n := P.homeo_symm_eq_sub
  have hkd : ∀ y, dist (k y) y ≤ M := fun y => by
    rw [dist_eq_norm, show k y - y = -(f (k y) • n) by
      rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
      nth_rewrite 1 [hk y]
      abel, norm_neg, norm_smul, hn, mul_one, Real.norm_of_nonneg (hf0 _).1]
    exact (hf0 _).2
  have hshrink : ∀ y, sqGap c r (k y) ≤ sqGap c r y := fun y => by
    have hy : y = k y - (-f (k y)) • n := by
      rw [neg_smul, sub_neg_eq_add]; exact eq_add_of_sub_eq (hk y).symm
    have h := sqGap_sub_smul c r hn (k y) (-f (k y))
    rw [← hy] at h
    rcases eq_or_ne (f (k y)) 0 with h0 | h0
    · rw [h, h0]; simp
    · nlinarith [hnear _ (hsupp _ h0).le, (hf0 (k y)).1]
  -- along the curve the push is explicit
  let Z : ℝ → ℝ := fun u => M * Sx (γ u)
  have hkγ : ∀ u, |u - a| ≤ δ₁ → k (γ u) = γ u - Z u • n := fun u hu => by
    have hx : dist (k (γ u)) p ≤ χ.rIn := by
      show _ ≤ ε / 2
      linarith [dist_triangle (k (γ u)) (γ u) p, hkd (γ u), (hev u hu).2.1]
    have hσ : σ (k (γ u)) = σ (γ u) := by
      simp only [σ]
      rw [hk, show γ u - f (k (γ u)) • n - p = γ u - p - f (k (γ u)) • n by abel, inner_sub_left,
        real_inner_smul_left, hnv, mul_zero, sub_zero]
    conv_lhs => rw [hk]
    simp [f, Z, Sx, hσ, χ.one_of_mem_closedBall (mem_closedBall.2 hx)]
  let G : ℝ → ℝ := fun u => sqGap c r (γ u - Z u • n)
  have hZd : ∀ u, ∃ Z', HasDerivAt Z Z' u ∧ (|u - a| ≤ δ₁ → 0 ≤ Z') := fun u => by
    refine ⟨M * (deriv Real.smoothTransition ((σ (γ u) - σ (γ s₀)) / τ) * (⟪deriv γ u, v⟫ / τ)),
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp u
        (((hσd u).sub_const _).div_const τ)).const_mul M, fun hu => ?_⟩
    exact mul_nonneg hM.le (mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg)
      (div_nonneg (hev u hu).2.2.1.le hτ.le))
  choose Z' hZ' hZ'0 using hZd
  have hGd : ∀ u, HasDerivAt G (2 * ⟪γ u - c, deriv γ u⟫ - 2 * Z' u * (⟪γ u - c, n⟫ - Z u) -
      2 * Z u * ⟪deriv γ u, n⟫) u := fun u =>
    hasDerivAt_sqGap_sub_smul c r hn (hγ.differentiable (by simp) u).hasDerivAt (hZ' u)
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun u => (hGd u).continuousAt
  have hin : ∀ u ∈ Icc s₀ s₁, u ∈ Icc (a - δ) (a + δ) := fun u hu =>
    ⟨by linarith [hs₀.1, hu.1], by linarith [hs₁.2, hu.2]⟩
  have hGneg : ∀ u ∈ Icc s₀ s₁, 2 * ⟪γ u - c, deriv γ u⟫ - 2 * Z' u * (⟪γ u - c, n⟫ - Z u) -
      2 * Z u * ⟪deriv γ u, n⟫ < 0 := fun u hu => by
    have hu' := hlong u (hin u hu)
    have h1 := (hwin u (abs_le.2 ⟨by simp only [s₀] at hu; linarith [hu.1],
      by simp only [s₁] at hu; linarith [hu.2]⟩)).2
    have hd : dist (γ u) p ≤ ε := by linarith [(hev u hu').2.1]
    have hZ0 : 0 ≤ Z u := mul_nonneg hM.le (Real.smoothTransition.nonneg _)
    have hZM : Z u ≤ M := mul_le_of_le_one_right hM.le (Real.smoothTransition.le_one _)
    have h2 : 0 ≤ Z' u * (⟪γ u - c, n⟫ - Z u) :=
      mul_nonneg (hZ'0 u hu') (by linarith [hnear _ hd, min_le_right ρ (r / 4)])
    have h3 : |Z u * ⟪deriv γ u, n⟫| ≤ M := by
      rw [abs_mul, abs_of_nonneg hZ0]
      exact (mul_le_mul hZM (hev u hu').2.2.2.le (abs_nonneg _) hM.le).trans_eq (mul_one _)
    have h4 : 2 * M ≤ Q / (2 * δ) := by
      rw [hMQ, le_div_iff₀ (by linarith), show 2 * (2 * Q / r) * (2 * δ) = Q * (8 * δ / r) by ring]
      refine mul_le_of_le_one_right hQ.le ?_
      rw [div_le_one hr]
      linarith
    rw [neg_div] at h1
    linarith [(abs_le.1 h3).1]
  have hanti : StrictAntiOn G (Icc s₀ s₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hGc.continuousOn fun u hu => by
      rw [(hGd u).deriv]; exact hGneg u (interior_subset hu)
  have hS0 : ∀ u ∈ Icc (a - δ) (a + δ), u ≤ s₀ → Z u = 0 := fun u hu hle => by
    have h : σ (γ u) - σ (γ s₀) ≤ 0 :=
      sub_nonpos.2 (hσm.monotoneOn hu ⟨hs₀.1.le, by linarith [hs₀.2]⟩ hle)
    simp [Z, Sx, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hτ.le)]
  have hS1 : ∀ u ∈ Icc (a - δ) (a + δ), s₁ ≤ u → Z u = M := fun u hu hle => by
    have h : τ ≤ σ (γ u) - σ (γ s₀) :=
      sub_le_sub_right (hσm.monotoneOn ⟨hs₁.1.le, by linarith [hs₁.2]⟩ hu hle) _
    simp [Z, Sx, Real.smoothTransition.one_of_one_le ((one_le_div hτ).2 h)]
  have hbef : ∀ u ∈ Icc (a - δ) s₀, 0 < G u := fun u hu => by
    have hu' : u ∈ Icc (a - δ) (a + δ) := ⟨hu.1, by linarith [hu.2, hs₀.2]⟩
    simp only [G, hS0 u hu' hu.2, zero_smul, sub_zero]
    exact (sqGap_pos_iff hr.le).2 (hbefore u
      ⟨(hev u (hlong u hu')).1.1, by linarith [hu.2, hs₀.2]⟩)
  have haft : ∀ u ∈ Icc s₁ (a + δ), G u < 0 := fun u hu => by
    have hu' : u ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hu.1, hs₁.1], hu.2⟩
    have hd : dist (γ u) p ≤ ε := by linarith [(hev u (hlong u hu')).2.1]
    have hqu : q u ≤ Q := by
      rcases le_or_gt u a with h | h
      · exact hmax ⟨hu'.1, h⟩
      · exact ((sqGap_neg_iff hr.le).2 (mem_ball.2
          (hafter u ⟨h, (hev u (hlong u hu')).1.2⟩))).le.trans hQ.le
    simp only [G, hS1 u hu' hu.1]
    rw [sqGap_sub_smul c r hn]
    have hMr : M * r = 2 * Q := by rw [hMQ]; field_simp
    nlinarith [hnear _ hd, min_le_right ρ (r / 4)]
  obtain ⟨a', ha', hsign⟩ := exists_root_of_drop hGc hs₀.1.le (by linarith [hs₁.2])
    (by simp only [s₀, s₁]; linarith) hbef haft hanti
  have hmonoσ : MonotoneOn (fun t => σ (γ t)) (Icc (a - δ₀) (a + δ₀)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ => (hσd u).continuousAt.continuousWithinAt)
      (fun u _ => (hσd u).differentiableAt.differentiableWithinAt)
      fun u hu => by
        rw [(hσd u).deriv]
        exact (hmono u (abs_le.2 ⟨by linarith [(interior_subset hu).1],
          by linarith [(interior_subset hu).2]⟩)).le
  have hδ₀' : a - δ₀ ≤ a - δ ∧ a + δ ≤ a + δ₀ :=
    ⟨(hev (a - δ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδ₁')).1.1,
      (hev (a + δ) (by rw [add_sub_cancel_left, abs_of_pos hδ]; exact hδ₁')).1.2⟩
  have hball : ∀ y ∈ ball c r, k y ∈ ball c r := fun y hy =>
    (sqGap_neg_iff hr.le).1 ((hshrink y).trans_lt ((sqGap_neg_iff hr.le).2 hy))
  refine ⟨P, a', by linarith [hδ₀'.1, hs₀.1, ha'.1], ha'.2.trans_lt hs₁.2, fun x hx => ?_,
    fun y => (hkd y).trans hMμ, fun y hy => ?_, hball, fun u hu => ?_, ?_⟩
  · exact (hsupp x hx).trans_le (min_le_left _ _)
  · exact (sqGap_nonpos_iff hr.le).1 ((hshrink y).trans ((sqGap_nonpos_iff hr.le).2 hy))
  · show (dist (k (γ u)) c ≤ r ↔ _) ∧ (dist (k (γ u)) c < r ↔ _)
    rcases lt_or_ge u (a - δ) with hlo | hlo
    · have h : σ (γ u) - σ (γ s₀) ≤ 0 := sub_nonpos.2 (hmonoσ hu
        ⟨by linarith [hδ₀'.1, hs₀.1], by linarith [hs₀.2]⟩ (by linarith [hs₀.1]))
      have h0 : k (γ u) = γ u := P.homeo_symm_apply_of_dist_eq_zero (show f (γ u) = 0 by
        simp [f, Sx, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hτ.le)])
      have h1 := hbefore u ⟨hu.1, by linarith⟩
      rw [h0]
      exact ⟨iff_of_false h1.not_ge (by linarith [hs₀.1, ha'.1]),
        iff_of_false h1.le.not_gt (by linarith [hs₀.1, ha'.1])⟩
    rcases lt_or_ge (a + δ) u with hhi | hhi
    · have h1 : dist (k (γ u)) c < r :=
        mem_ball.1 (hball _ (mem_ball.2 (hafter u ⟨by linarith, hu.2⟩)))
      exact ⟨iff_of_true h1.le (by linarith [ha'.2, hs₁.2]),
        iff_of_true h1 (by linarith [ha'.2, hs₁.2])⟩
    rw [← mem_closedBall, ← mem_ball, ← sqGap_nonpos_iff hr.le, ← sqGap_neg_iff hr.le,
      hkγ u (hlong u ⟨hlo, hhi⟩)]
    exact hsign u ⟨hlo, hhi⟩
  · show ⟪k (γ a') - c, deriv (fun t => k (γ t)) a'⟫ < 0
    have hev' : (fun t => k (γ t)) =ᶠ[𝓝 a'] fun t => γ t - Z t • n :=
      Filter.eventually_of_mem (Ioo_mem_nhds (show a - δ < a' by linarith [hs₀.1, ha'.1])
        (show a' < a + δ by linarith [hs₁.2, ha'.2]))
        fun u hu => hkγ u (hlong u (Ioo_subset_Icc_self hu))
    have hd : HasDerivAt (fun t => γ t - Z t • n) (deriv γ a' - Z' a' • n) a' :=
      (hγ.differentiable (by simp) a').hasDerivAt.sub ((hZ' a').smul_const n)
    rw [hkγ a' (hlong a' (hin a' ha')), hev'.deriv_eq, hd.deriv]
    have h2 : HasDerivAt G (2 * ⟪γ a' - Z a' • n - c, deriv γ a' - Z' a' • n⟫) a' :=
      (hd.sub_const c).norm_sq.sub_const _
    linarith [hGneg a' ha', h2.unique (hGd a')]

end FloerLinks.MoveStep
