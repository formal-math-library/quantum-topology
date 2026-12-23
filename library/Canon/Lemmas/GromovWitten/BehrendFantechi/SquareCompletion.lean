/-
A double zero in a continuous family of holomorphic functions.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.HolomorphicElimination
import Canon.Lemmas.GromovWitten.BranchMap.MarkPowerSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Completing the square in a family

A holomorphic function `D (s, p)` of `s`, continuous in a parameter `p`, with a double zero at
`s = 0` for `p = p₀` is the product of a quadratic polynomial `(s - m p) ^ 2 - t p` and of the
square of a function without zeros.  So the equation `w ^ 2 = D (s, p)` becomes `x y = t p`.

Route: the power sums of the two zeros are circle integrals, so they are continuous in `p`; the
second factor is a Cauchy integral over the same circle.

## Main results

* `GromovWitten.exists_quadratic_mul`: the quadratic polynomial.
* `GromovWitten.exists_square_completion`: the square.
-/

open Set Filter Topology Metric

noncomputable section

namespace GromovWitten

/-- A holomorphic function is the product over its zeros in a disc, with multiplicity, and of a
function without zeros there. -/
theorem exists_eq_prod_mul {U : Set ℂ} {R : ℝ} (hU : IsOpen U) (hK : closedBall 0 R ⊆ U) {d : ℕ}
    {b : Fin d → ℂ} (hb : ∀ i, b i ∈ closedBall (0 : ℂ) R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U)
    (hcard : ∀ z ∈ closedBall (0 : ℂ) R, Nat.card {i // b i = z} = analyticOrderAt h z) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u U ∧ (∀ z ∈ closedBall (0 : ℂ) R, u z ≠ 0) ∧
      ∀ z, h z = (∏ i, (z - b i)) * u z := by
  classical
  induction d generalizing h with
  | zero =>
    refine ⟨h, hh, fun z hz => ?_, fun z => by simp⟩
    have h1 := hcard z hz
    rwa [Nat.card_of_isEmpty, Nat.cast_zero, eq_comm,
      (hh.analyticAt (hU.mem_nhds (hK hz))).analyticOrderAt_eq_zero] at h1
  | succ d ih =>
    have h0 : h (b 0) = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero (by
      rw [← hcard _ (hb 0)]
      have : Nonempty {i // b i = b 0} := ⟨⟨0, rfl⟩⟩
      exact Nat.cast_ne_zero.2 Nat.card_pos.ne')
    have h1 (z) : h z = (z - b 0) * dslope h (b 0) z := by
      simpa [h0] using (sub_smul_dslope h (b 0) z).symm
    have hd : DifferentiableOn ℂ (dslope h (b 0)) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds (hK (hb 0)))).2 hh
    have hcard' (z) (hz : z ∈ closedBall (0 : ℂ) R) :
        Nat.card {i : Fin d // b i.succ = z} = analyticOrderAt (dslope h (b 0)) z := by
      have h2 := hcard z hz
      rw [show h = (fun z => z - b 0) * dslope h (b 0) from funext h1,
        analyticOrderAt_mul (by fun_prop) (hd.analyticAt (hU.mem_nhds (hK hz))),
        Nat.card_eq_fintype_card, Fintype.card_subtype, Fin.card_filter_univ_succ] at h2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      split_ifs at h2 with h3
      · subst h3
        have h4 := (analyticAt_id (𝕜 := ℂ) (z := b 0)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
          (by simp)
        rw [show (fun w => w - b 0) = (id · - id (b 0)) from rfl, h4, Nat.cast_succ, add_comm] at h2
        exact ENat.add_right_injective_of_ne_top ENat.one_ne_top h2
      · rwa [(show AnalyticAt ℂ (fun z => z - b 0) z by fun_prop).analyticOrderAt_eq_zero.2
          (sub_ne_zero.2 (Ne.symm h3)), zero_add] at h2
    obtain ⟨u, hu, hu0, huh⟩ := ih (fun i => hb i.succ) hd hcard'
    exact ⟨u, hu, hu0, fun z => by rw [h1, huh, Fin.prod_univ_succ, mul_assoc]⟩

variable {B : Type*} [TopologicalSpace B]

/-- **The derivative** of a continuous family of holomorphic functions is continuous. -/
theorem continuousAt_deriv_family {D : ℂ × B → ℂ} {q₀ : ℂ × B}
    (hD : ∀ᶠ q in 𝓝 q₀, ContinuousAt D q ∧ DifferentiableAt ℂ (fun s => D (s, q.2)) q.1) :
    ContinuousAt (fun q : ℂ × B => deriv (fun s => D (s, q.2)) q.1) q₀ := by
  obtain ⟨S, hS, N, hN, hSN⟩ := mem_nhds_prod_iff.1 hD
  have h1 : TendstoLocallyUniformlyOn (fun p s => D (s, p)) (fun s => D (s, q₀.2)) (𝓝 q₀.2)
      (interior S) := by
    have h (s) (hs : s ∈ interior S) : ContinuousAt D (s, q₀.2) :=
      (hSN (mk_mem_prod (interior_subset hs) (mem_of_mem_nhds hN))).1
    refine tendstoLocallyUniformlyOn_of_tendsto (fun s hs => ?_) fun s hs => ?_
    · exact ((h s hs).comp (f := fun s => (s, q₀.2)) (by fun_prop)).continuousWithinAt
    · rw [← nhds_prod_eq]
      exact ((h s hs).comp_of_eq (f := Prod.swap) continuous_swap.continuousAt rfl).tendsto
  have h2 : ∀ᶠ p in 𝓝 q₀.2, DifferentiableOn ℂ (fun s => D (s, p)) (interior S) :=
    mem_of_superset hN fun p hp s hs =>
      (hSN (mk_mem_prod (interior_subset hs) hp)).2.differentiableWithinAt
  exact tendsto_apply_of_tendstoLocallyUniformlyOn (h1.deriv h2 isOpen_interior) isOpen_interior
    (h2.self_of_nhds.deriv isOpen_interior).continuousOn continuousAt_snd
    (mem_interior_iff_mem_nhds.2 hS) continuousAt_fst

/-- **A double zero in a family**: the function is the product of a quadratic polynomial and of a
function without zeros. -/
theorem exists_quadratic_mul {p₀ : B} {D : ℂ × B → ℂ} (hD : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀),
      ContinuousAt D q ∧ DifferentiableAt ℂ (fun s => D (s, q.2)) q.1)
    (h2 : analyticOrderAt (fun s => D (s, p₀)) 0 = 2) :
    ∃ (m t : B → ℂ) (W : ℂ × B → ℂ), m p₀ = 0 ∧ t p₀ = 0 ∧
      (∀ᶠ p in 𝓝 p₀, ContinuousAt m p ∧ ContinuousAt t p) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), ContinuousAt W q ∧ DifferentiableAt ℂ (fun s => W (s, q.2)) q.1 ∧
        W q ≠ 0 ∧ D q = ((q.1 - m q.2) ^ 2 - t q.2) * W q := by
  -- a circle without zeros round the double zero
  obtain ⟨S, hS, N, hN, hSN⟩ := mem_nhds_prod_iff.1 hD
  have h0 : AnalyticAt ℂ (fun s => D (s, p₀)) 0 := by
    by_contra h
    simp [analyticOrderAt_of_not_analyticAt h] at h2
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), D (s, p₀) ≠ 0 :=
    h0.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => by
      simp [analyticOrderAt_eq_top.2 h] at h2
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 (inter_mem hS (eventually_nhdsWithin_iff.1 h1))
  obtain ⟨R, hR, hRδ⟩ := exists_between hδ
  have hK : closedBall (0 : ℂ) R ⊆ ball 0 δ := closedBall_subset_ball hRδ
  have hsph : sphere (0 : ℂ) R ⊆ ball 0 δ := sphere_subset_closedBall.trans hK
  let good (p : B) : Prop := (∀ s ∈ ball (0 : ℂ) δ, ContinuousAt D (s, p) ∧
    DifferentiableAt ℂ (fun s => D (s, p)) s) ∧ ∀ s ∈ sphere (0 : ℂ) R, D (s, p) ≠ 0
  have hgood : ∀ᶠ p in 𝓝 p₀, good p := by
    have h3 : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ ball (0 : ℂ) δ, ContinuousAt D (s, p) ∧
        DifferentiableAt ℂ (fun s => D (s, p)) s :=
      mem_of_superset hN fun p hp s hs => hSN (mk_mem_prod (hδS hs).1 hp)
    refine h3.and
      ((isCompact_sphere (0 : ℂ) R).eventually_forall_of_forall_eventually fun s hs => ?_)
    exact ((h3.self_of_nhds s (hsph hs)).1.comp_of_eq (f := Prod.swap) continuous_swap.continuousAt
      rfl).eventually_ne ((hδS (hsph hs)).2 (ne_of_mem_sphere hs hR.ne'))
  have hev {p} (hp : ∀ᶠ p in 𝓝 p, good p) {s} (hs : s ∈ ball (0 : ℂ) δ) :
      ∀ᶠ q in 𝓝 (s, p), ContinuousAt D q ∧ DifferentiableAt ℂ (fun s => D (s, q.2)) q.1 :=
    mem_of_superset (prod_mem_nhds (isOpen_ball.mem_nhds hs) hp) fun q hq => hq.2.1 _ hq.1
  -- the power sums of the zeros inside
  let P (k : ℕ) (p : B) : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
    ∮ s in C(0, R), s ^ k * deriv (fun s => D (s, p)) s / D (s, p)
  have hP {p} (hp : ∀ᶠ p in 𝓝 p, good p) (k : ℕ) : ContinuousAt (P k) p := by
    have h3 {p} (hp : ∀ᶠ p in 𝓝 p, good p) {s} (hs : s ∈ sphere (0 : ℂ) R) : ContinuousAt
        (fun q : ℂ × B => q.1 ^ k * deriv (fun s => D (s, q.2)) q.1 / D q) (s, p) :=
      ((continuousAt_fst.pow k).mul (continuousAt_deriv_family (hev hp (hsph hs)))).div
        (hev hp (hsph hs)).self_of_nhds.1 (hp.self_of_nhds.2 s hs)
    have h4 {p} (hp : ∀ᶠ p in 𝓝 p, good p) : ContinuousOn
        (fun s => s ^ k * deriv (fun s => D (s, p)) s / D (s, p)) (sphere 0 R) := fun s hs =>
      ((h3 hp hs).comp (f := fun s => (s, p)) (by fun_prop)).continuousWithinAt
    refine (tendsto_circleIntegral hR.le (fun s hs => ?_) (h4 hp)
      (hp.eventually_nhds.mono fun p hp => h4 hp)).const_mul _
    rw [← nhds_prod_eq]
    exact ((h3 hp hs).comp_of_eq (f := Prod.swap) continuous_swap.continuousAt rfl).tendsto
  have hz {p} (hp : good p) : ∃ (d : ℕ) (b : Fin d → ℂ) (u : ℂ → ℂ), (∀ i, ‖b i‖ < R ∧
      D (b i, p) = 0) ∧ (Nat.card {i // b i = 0} = analyticOrderAt (fun s => D (s, p)) 0) ∧
      (∀ k, P k p = ∑ i, b i ^ k) ∧ DifferentiableOn ℂ u (ball 0 δ) ∧
      (∀ s ∈ closedBall (0 : ℂ) R, u s ≠ 0) ∧ ∀ s, D (s, p) = (∏ i, (s - b i)) * u s := by
    have h3 : DifferentiableOn ℂ (fun s => D (s, p)) (ball 0 δ) := fun s hs =>
      (hp.1 s hs).2.differentiableWithinAt
    obtain ⟨d, b, hb, -, hcard, hsum⟩ :=
      FurtherTheory.exists_fin_zeros hR isOpen_ball hK h3 hp.2
    obtain ⟨u, hu, hu0, huD⟩ := exists_eq_prod_mul isOpen_ball hK
      (fun i => mem_closedBall_zero_iff.2 (hb i).1.le) h3 hcard
    refine ⟨d, b, u, hb, hcard 0 (mem_closedBall_self hR.le), fun k => ?_, hu, hu0, huD⟩
    have h4 := hsum (fun s => s ^ k) (by fun_prop)
    simp only [P]
    rw [h4, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]
  have hp₀ : P 0 p₀ = 2 ∧ ∀ k ≠ 0, P k p₀ = 0 := by
    obtain ⟨d, b, -, hb, hcard, hsum, -⟩ := hz hgood.self_of_nhds
    have hb0 (i) : b i = 0 := by
      by_contra h
      exact (hδS (mem_ball_zero_iff.2 ((hb i).1.trans hRδ))).2 h (hb i).2
    rw [h2, show Nat.card {i // b i = 0} = d by simp [hb0]] at hcard
    obtain rfl : d = 2 := by exact_mod_cast hcard
    exact ⟨by simp [hsum], fun k hk => by simp [hsum, hb0, hk]⟩
  have hnear : ∀ᶠ p in 𝓝 p₀, good p ∧ ‖P 0 p - 2‖ < 1 :=
    hgood.and (((hP hgood.eventually_nhds.self_of_nhds 0).sub_const 2).norm.eventually_lt_const
      (by simp [hp₀.1]))
  -- the factors
  let m (p : B) : ℂ := P 1 p / 2
  let t (p : B) : ℂ := P 2 p / 2 - m p ^ 2
  let W (q : ℂ × B) : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C(0, R), D (z, q.2) / ((z - m q.2) ^ 2 - t q.2) / (z - q.1)
  have hW {p} (hp : good p ∧ ‖P 0 p - 2‖ < 1) : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 R) ∧
      (∀ s ∈ ball (0 : ℂ) R, u s ≠ 0 ∧ W (s, p) = u s ∧ D (s, p) = ((s - m p) ^ 2 - t p) * u s) ∧
      ∀ s ∈ sphere (0 : ℂ) R, (s - m p) ^ 2 - t p ≠ 0 := by
    obtain ⟨d, b, u, -, -, hsum, hu, hu0, huD⟩ := hz hp.1
    obtain rfl : d = 2 := by
      have h3 : ‖(((d : ℤ) - 2 : ℤ) : ℂ)‖ < 1 := by simpa [hsum] using hp.2
      rw [Complex.norm_intCast] at h3
      have h4 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |(d : ℤ) - 2| < 1)
      omega
    have hm (s) : ∏ i, (s - b i) = (s - m p) ^ 2 - t p := by
      simp only [m, t, hsum, Fin.prod_univ_two, Fin.sum_univ_two]
      ring
    simp only [hm] at huD
    have h3 (s) (hs : s ∈ sphere (0 : ℂ) R) : (s - m p) ^ 2 - t p ≠ 0 := fun h =>
      hp.1.2 s hs (by rw [huD, h, zero_mul])
    refine ⟨u, hu.mono (ball_subset_closedBall.trans hK), fun s hs =>
      ⟨hu0 s (ball_subset_closedBall hs), ?_, huD s⟩, h3⟩
    refine Eq.trans ?_
      (Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        countable_empty hs (hu.continuousOn.mono hK) fun z hz => (hu z (hK (ball_subset_closedBall
          hz.1))).differentiableAt (isOpen_ball.mem_nhds (hK (ball_subset_closedBall hz.1))))
    simp only [W]
    rw [smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    rw [huD, mul_div_cancel_left₀ _ (h3 z hz), smul_eq_mul, div_eq_inv_mul]
  have hmt {p} (hp : ∀ᶠ p in 𝓝 p, good p) : ContinuousAt m p ∧ ContinuousAt t p :=
    ⟨(hP hp 1).div_const 2, ((hP hp 2).div_const 2).sub (((hP hp 1).div_const 2).pow 2)⟩
  have hWc {p} (hp : ∀ᶠ p in 𝓝 p, good p ∧ ‖P 0 p - 2‖ < 1) {s} (hs : s ∈ ball (0 : ℂ) R) :
      ContinuousAt W (s, p) := by
    have h3 {p} (hp : ∀ᶠ p in 𝓝 p, good p ∧ ‖P 0 p - 2‖ < 1) {s} (hs : s ∈ ball (0 : ℂ) R) {z}
        (hz : z ∈ sphere (0 : ℂ) R) : ContinuousAt (fun y : (ℂ × B) × ℂ =>
          D (y.2, y.1.2) / ((y.2 - m y.1.2) ^ 2 - t y.1.2) / (y.2 - y.1.1)) ((s, p), z) := by
      have hp' := hp.mono fun p h => h.1
      have h4 : ContinuousAt (fun y : (ℂ × B) × ℂ => D (y.2, y.1.2)) ((s, p), z) :=
        (hev hp' (hsph hz)).self_of_nhds.1.comp_of_eq (f := fun y : (ℂ × B) × ℂ => (y.2, y.1.2))
          (by fun_prop) rfl
      have h5 : ContinuousAt (fun y : (ℂ × B) × ℂ => m y.1.2) ((s, p), z) :=
        (hmt hp').1.comp_of_eq (f := fun y : (ℂ × B) × ℂ => y.1.2) (by fun_prop) rfl
      have h6 : ContinuousAt (fun y : (ℂ × B) × ℂ => t y.1.2) ((s, p), z) :=
        (hmt hp').2.comp_of_eq (f := fun y : (ℂ × B) × ℂ => y.1.2) (by fun_prop) rfl
      obtain ⟨-, -, -, h7⟩ := hW hp.self_of_nhds
      refine (h4.div (((continuousAt_snd.sub h5).pow 2).sub h6) (h7 z hz)).div
        (by fun_prop) (sub_ne_zero.2 fun h : z = s => ?_)
      rw [mem_ball_zero_iff, ← h, mem_sphere_zero_iff_norm.1 hz] at hs
      exact hs.false
    have h4 {p} (hp : ∀ᶠ p in 𝓝 p, good p ∧ ‖P 0 p - 2‖ < 1) {s} (hs : s ∈ ball (0 : ℂ) R) :
        ContinuousOn (fun z => D (z, p) / ((z - m p) ^ 2 - t p) / (z - s)) (sphere 0 R) :=
      fun z hz => ((h3 hp hs hz).comp (f := fun z => ((s, p), z)) (by fun_prop)).continuousWithinAt
    refine (tendsto_circleIntegral hR.le (fun z hz => ?_) (h4 hp hs) ?_).const_mul _
    · rw [← nhds_prod_eq]
      exact h3 hp hs hz
    · exact mem_of_superset (prod_mem_nhds (isOpen_ball.mem_nhds hs) hp.eventually_nhds)
        fun q hq => h4 hq.2 hq.1
  refine ⟨m, t, W, by simp [m, hp₀], by simp [t, m, hp₀],
    hgood.eventually_nhds.mono fun p hp => hmt hp, ?_⟩
  filter_upwards [prod_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR)) hnear.eventually_nhds]
    with ⟨s, p⟩ ⟨hs, hp⟩
  obtain ⟨u, hu, hu', -⟩ := hW hp.self_of_nhds
  refine ⟨hWc hp hs, (hu.differentiableAt (isOpen_ball.mem_nhds hs)).congr_of_eventuallyEq
    (mem_of_superset (isOpen_ball.mem_nhds hs) fun s hs => (hu' s hs).2.1), ?_, ?_⟩
  · rw [(hu' s hs).2.1]
    exact (hu' s hs).1
  · rw [(hu' s hs).2.1]
    exact (hu' s hs).2.2

/-- **Completing the square** at a double zero in a family: up to the square of a function without
zeros the function is a quadratic polynomial. -/
theorem exists_square_completion {p₀ : B} {D : ℂ × B → ℂ}
    (hc : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), ContinuousAt D q)
    (hd : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), DifferentiableAt ℂ (fun s => D (s, q.2)) q.1)
    (h2 : analyticOrderAt (fun s => D (s, p₀)) 0 = 2) :
    ∃ (m t : B → ℂ) (V : ℂ × B → ℂ), m p₀ = 0 ∧ t p₀ = 0 ∧
      (∀ᶠ p in 𝓝 p₀, ContinuousAt m p ∧ ContinuousAt t p) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), ContinuousAt V q ∧ DifferentiableAt ℂ (fun s => V (s, q.2)) q.1 ∧
        V q ≠ 0 ∧ D q = ((q.1 - m q.2) ^ 2 - t q.2) * V q ^ 2 := by
  obtain ⟨m, t, W, hm, ht, hmt, hW⟩ := exists_quadratic_mul (hc.and hd) h2
  have hw := hW.self_of_nhds.2.2.1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (W (0, p₀)) two_pos
  have hslit : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), W q / W (0, p₀) ∈ Complex.slitPlane :=
    (hW.self_of_nhds.1.div_const _).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp [div_self hw]))
  refine ⟨m, t, fun q => c * (W q / W (0, p₀)) ^ ((2 : ℕ)⁻¹ : ℂ), hm, ht, hmt, ?_⟩
  filter_upwards [hslit, hW] with q hq ⟨h1, h3, h4, h5⟩
  have hV : (c * (W q / W (0, p₀)) ^ ((2 : ℕ)⁻¹ : ℂ)) ^ 2 = W q := by
    rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, hc, mul_div_cancel₀ _ hw]
  refine ⟨continuousAt_const.mul ((h1.div_const _).cpow continuousAt_const hq),
    (DifferentiableAt.cpow_const (h3.div_const _) hq).const_mul c, fun h => h4 ?_, by rwa [hV]⟩
  rw [← hV, h, zero_pow two_ne_zero]

end GromovWitten
