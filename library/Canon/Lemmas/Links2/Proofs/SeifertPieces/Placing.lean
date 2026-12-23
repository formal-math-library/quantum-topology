/-
Any two placings of the blocks of a Seifert decomposition are joined by a smooth family.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelPieces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving the blocks of a Seifert decomposition

The solid tori of the chains and of the handles of a Seifert decomposition lie over disjoint small
discs of the punctured disc. Finitely many points of a punctured disc can be moved to any other
positions along smooth paths without meeting, so that any two placings of small discs are joined
by a smooth family of placings.

## Main result

* `Published2.Links.SeifertPieces.exists_path`
-/

open Canon Complex Filter Metric Set Topology
open scoped ContDiff

namespace Published2.Links.SeifertPieces

/-- The point of the parabola of height `s` over the point `v` of the unit interval. -/
noncomputable def parabola (s v : ℝ) : ℂ := ⟨v, s * (v * (1 - v))⟩

/-- The combination of two complex numbers with the weight on a parabola. -/
noncomputable def bend (s : ℝ) (p q : ℂ) (v : ℝ) : ℂ := p + parabola s v * (q - p)

variable {s v : ℝ} {p q : ℂ}

theorem bend_zero : bend s p q 0 = p := by
  have e : parabola s 0 = 0 := Complex.ext rfl (by simp [parabola])
  rw [bend, e, zero_mul, add_zero]

theorem bend_one : bend s p q 1 = q := by
  have e : parabola s 1 = 1 := Complex.ext rfl (by simp [parabola])
  rw [bend, e, one_mul, add_sub_cancel]

theorem contDiff_bend (s : ℝ) (p q : ℂ) : ContDiff ℝ ∞ (bend s p q) := by
  have e : parabola s = fun v : ℝ => (v : ℂ) + ((s * (v * (1 - v)) : ℝ) : ℂ) * I :=
    funext fun v => mk_eq_add_mul_I _ _
  unfold bend
  rw [e]
  have h : ContDiff ℝ ∞ fun v : ℝ => s * (v * (1 - v)) := by fun_prop
  exact contDiff_const.add (((ofRealCLM.contDiff).add
    ((ofRealCLM.contDiff.comp h).mul contDiff_const)).mul contDiff_const)

theorem bend_sub_bend {p' q' : ℂ} : bend s p q v - bend s p' q' v = bend s (p - p') (q - q') v := by
  simp only [bend]
  ring

/-- For all but one small height the path between two non-zero numbers misses zero. -/
theorem eventually_bend_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, bend s p q v ≠ 0 := by
  set b := p / (p - q) with hb
  have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * (b.re * (1 - b.re)) ≠ b.im ∨ b.re * (1 - b.re) = 0 := by
    by_cases h0 : b.re * (1 - b.re) = 0
    · exact .of_forall fun _ => .inr h0
    by_cases h1 : b.im / (b.re * (1 - b.re)) = 0
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine .inl fun e => hs.ne' ?_
      rwa [← e, mul_div_cancel_right₀ _ h0] at h1
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h1))] with s hs
      exact .inl fun e => hs (by rw [← e, mul_div_cancel_right₀ _ h0])
  filter_upwards [hne] with s hs v hv e
  have hpq : p - q ≠ 0 := fun h => hp (by
    rwa [bend, show q - p = 0 by rw [← neg_sub, h, neg_zero], mul_zero, add_zero] at e)
  have hv' : parabola s v = b := by
    rw [hb, eq_div_iff hpq]
    rw [bend] at e
    linear_combination -e
  have hre : v = b.re := congrArg re hv'
  have him : s * (v * (1 - v)) = b.im := congrArg im hv'
  rcases hs with hs | hs
  · exact hs (hre ▸ him)
  · rw [← hre] at hs
    rcases mul_eq_zero.1 hs with rfl | hs
    · exact hp (bend_zero.symm.trans e)
    · obtain rfl : v = 1 := by linarith
      exact hq (bend_one.symm.trans e)

/-- Small heights keep the path in the open unit disc. -/
theorem eventually_norm_bend_lt (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ‖bend s p q v‖ < 1 := by
  have hm : 0 < 1 - max ‖p‖ ‖q‖ := sub_pos.2 (max_lt hp hq)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hm)] with
    s (hs : 0 < s) (hs' : s < _) v hv
  have e : bend s p q v =
      (1 - v : ℝ) * p + (v : ℝ) * q + (s * (v * (1 - v)) : ℝ) * (I * (q - p)) := by
    rw [bend, parabola, mk_eq_add_mul_I]
    push_cast
    ring
  have h1 : ‖((1 - v : ℝ) : ℂ) * p‖ ≤ (1 - v) * max ‖p‖ ‖q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hv.2])]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hv.2])
  have h2 : ‖((v : ℝ) : ℂ) * q‖ ≤ v * max ‖p‖ ‖q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.1]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hv.1
  have h3 : ‖((s * (v * (1 - v)) : ℝ) : ℂ) * (I * (q - p))‖ ≤ s := by
    have hn : 0 ≤ s * (v * (1 - v)) :=
      mul_nonneg hs.le (mul_nonneg hv.1 (by linarith [hv.2]))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn, norm_mul, norm_I, one_mul]
    have h4 : ‖q - p‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have h5 : v * (1 - v) ≤ 1 / 2 := by nlinarith [sq_nonneg (v - 1 / 2)]
    have h6 : s * (v * (1 - v)) ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left h5 hs.le
    nlinarith [norm_nonneg (q - p)]
  rw [e]
  refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  linarith

/-- A positive continuous function on the unit interval is at least some positive number. -/
theorem eventually_lt_of_pos {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ v ∈ Icc (0 : ℝ) 1, 0 < f v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, 4 * ε < f v := by
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hf.continuousOn
  have hc : Tendsto (fun ε : ℝ => 4 * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually (gt_mem_nhds (h v₀ hv₀))] with ε hε v hv
  exact hε.trans_le (hmin hv)

variable {ι : Type*} [Finite ι] {y y' : ι → ℂ} {ρ ρ' : ℝ}

/-- Discs inside those of a placing form a placing. -/
theorem isBlockPlacing_of_le {ι : Type*} {y : ι → ℂ} (hy : IsBlockPlacing y ρ) (h0 : 0 < ρ')
    (h : ρ' ≤ ρ) : IsBlockPlacing y ρ' := by
  have hs : ∀ i, closedBall (y i) (2 * ρ') ⊆ closedBall (y i) (2 * ρ) := fun i =>
    closedBall_subset_closedBall (by linarith)
  exact ⟨h0, fun i j hij => (hy.disjoint hij).mono (hs i) (hs j),
    fun i hi => hy.ne_zero i (hs i hi), fun i => (hs i).trans (hy.subset_ball i)⟩

/-- Discs of a radius small against the distances of their centres form a placing. -/
theorem isBlockPlacing_of_lt {ι : Type*} {y : ι → ℂ} (h0 : 0 < ρ)
    (h1 : ∀ i j, i ≠ j → 4 * ρ < ‖y i - y j‖) (h2 : ∀ i, 4 * ρ < ‖y i‖)
    (h3 : ∀ i, 4 * ρ < 1 - ‖y i‖) : IsBlockPlacing y ρ where
  pos := h0
  disjoint i j hij := Set.disjoint_left.2 fun v hi hj => by
    rw [mem_closedBall_iff_norm] at hi hj
    have h4 := norm_sub_le_norm_sub_add_norm_sub (y i) v (y j)
    rw [norm_sub_rev (y i) v] at h4
    linarith [h1 i j hij]
  ne_zero i hi := by
    rw [mem_closedBall_iff_norm, zero_sub, norm_neg] at hi
    linarith [h2 i]
  subset_ball i v hv := by
    rw [mem_closedBall_iff_norm] at hv
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' v (y i), h3 i]

/-- Any two placings are joined, their discs once made small, by a smooth family of placings. -/
theorem exists_path (hy : IsBlockPlacing y ρ) (hy' : IsBlockPlacing y' ρ') :
    ∃ (ε : ℝ) (z : ℝ → ι → ℂ), 0 < ε ∧ ε ≤ ρ ∧ ε ≤ ρ' ∧ (∀ i, ContDiff ℝ ∞ fun u => z u i) ∧
      z 0 = y ∧ z 1 = y' ∧ ∀ u, IsBlockPlacing (z u) ε := by
  have hmem : ∀ {y : ι → ℂ} {ρ : ℝ}, IsBlockPlacing y ρ → ∀ i, y i ∈ closedBall (y i) (2 * ρ) :=
    fun hy i => mem_closedBall_self (by linarith [hy.pos])
  have hne : ∀ {y : ι → ℂ} {ρ : ℝ}, IsBlockPlacing y ρ → ∀ i, y i ≠ 0 := fun hy i e =>
    hy.ne_zero i (e ▸ hmem hy i)
  have hlt : ∀ {y : ι → ℂ} {ρ : ℝ}, IsBlockPlacing y ρ → ∀ i, ‖y i‖ < 1 := fun hy i =>
    mem_ball_zero_iff.1 (hy.subset_ball i (hmem hy i))
  have hsub : ∀ {y : ι → ℂ} {ρ : ℝ}, IsBlockPlacing y ρ → ∀ i j, i ≠ j → y i - y j ≠ 0 :=
    fun hy i j hij e => Set.disjoint_left.1 (hy.disjoint hij) (hmem hy i)
      (sub_eq_zero.1 e ▸ hmem hy j)
  obtain ⟨s, h1, h2, h3⟩ := ((eventually_all.2 fun i =>
    eventually_bend_ne_zero (hne hy i) (hne hy' i)).and ((eventually_all.2 fun i =>
      eventually_norm_bend_lt (hlt hy i) (hlt hy' i)).and (eventually_all.2 fun i =>
        eventually_all.2 fun j => eventually_all.2 fun hij : i ≠ j =>
          eventually_bend_ne_zero (hsub hy i j hij) (hsub hy' i j hij)))).exists
  have hc : ∀ p q, Continuous (bend s p q) := fun p q => (contDiff_bend s p q).continuous
  have h4 := eventually_all.2 fun i => eventually_lt_of_pos (hc (y i) (y' i)).norm fun v hv =>
    norm_pos_iff.2 (h1 i v hv)
  have h5 := eventually_all.2 fun i => eventually_lt_of_pos (continuous_const.sub
    (hc (y i) (y' i)).norm) fun v hv => sub_pos.2 (h2 i v hv)
  have h6 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij : i ≠ j =>
    eventually_lt_of_pos (hc (y i - y j) (y' i - y' j)).norm fun v hv =>
      norm_pos_iff.2 (h3 i j hij v hv)
  have h7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ ρ ∧ ε ≤ ρ' := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hy.pos),
      nhdsWithin_le_nhds (Iic_mem_nhds hy'.pos)] with ε h h' h'' using ⟨h, h', h''⟩
  obtain ⟨ε, h4, h5, h6, hε, hερ, hερ'⟩ := (h4.and (h5.and (h6.and h7))).exists
  have hu : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨ε, fun u i => bend s (y i) (y' i) (Real.smoothTransition u), hε, hερ, hερ',
    fun i => (contDiff_bend s _ _).comp Real.smoothTransition.contDiff,
    funext fun i => (congrArg _ Real.smoothTransition.zero).trans bend_zero,
    funext fun i => (congrArg _ Real.smoothTransition.one).trans bend_one, fun u =>
      isBlockPlacing_of_lt hε (fun i j hij => ?_) (fun i => h4 i _ (hu u)) fun i => h5 i _ (hu u)⟩
  rw [bend_sub_bend]
  exact h6 i j hij _ (hu u)

end Published2.Links.SeifertPieces
