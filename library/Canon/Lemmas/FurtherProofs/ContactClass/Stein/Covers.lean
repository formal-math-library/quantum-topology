/-
Coverings of the boundary of a Stein domain and of the walls of charts by few small balls.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Gauge
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Nets
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Coverings of the boundary and of the walls

Around each chart of an atlas with potentials, the cut-off functions of the chart vary near a wall
only.  In a small ball of another chart both the boundary of the Stein domain and the wall are
regular levels of real functions, with derivatives bounded from above and from below.  Hence they
are covered by few smaller balls: the number grows with the third power of the quotient of the
radii.

## Main results

* `FurtherProofs.ContactClass.Stein.exists_finset_boundary`: the boundary.
* `FurtherProofs.ContactClass.Stein.exists_finset_wall`: the walls.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
  {ρ : V → ℝ} {c : ℝ} (A : PotentialAtlas ρ c)

/-- The function `ρ` is smooth in the charts. -/
theorem contDiffAt_comp_symm (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (i : Fin A.card)
    {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4) : ContDiffAt ℝ ∞ (ρ ∘ (A.chart i).symm) b :=
  (hρ.contMDiffAt.comp b ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real
    (A.mem_maximalAtlas i))).contMDiffAt ((A.chart i).open_target.mem_nhds
      (A.subset_target i hb)))).contDiffAt

/-- The derivative of `ρ` in a chart is Lipschitz. -/
theorem norm_fderiv_comp_symm_sub_le (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (i : Fin A.card)
    {a b : ℂ × ℂ} (ha : a ∈ closedBall 0 4) (hb : b ∈ closedBall 0 4) :
    ‖fderiv ℝ (ρ ∘ (A.chart i).symm) b - fderiv ℝ (ρ ∘ (A.chart i).symm) a‖ ≤
      A.bound * ‖b - a‖ :=
  (convex_closedBall 0 4).norm_image_sub_le_of_norm_fderiv_le (fun z hz =>
    ((contDiffAt_comp_symm A hρ i hz).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))
    (fun z hz => (A.norm_fderiv_le i z hz).2) ha hb

/-- The boundary in a small ball is covered by few smaller balls. -/
theorem exists_finset_boundary (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R s : ℝ}, C ≤ R → 0 < s → s ≤ 1 / R → ∀ (i : Fin A.card) (a : ℂ × ℂ),
      ‖a‖ ≤ 1 → ∃ Z : Finset (ℂ × ℂ),
        (∀ z ∈ Z, ‖z - a‖ ≤ 1 / R ∧ ρ ((A.chart i).symm z) = c) ∧ (Z.card : ℝ) ≤ (C / (R * s)) ^ 3 ∧
        ∀ b, ‖b - a‖ ≤ 1 / R → ρ ((A.chart i).symm b) = c → ∃ z ∈ Z, ‖b - z‖ ≤ s := by
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := zero_lt_one.trans_le hB
  refine ⟨200 * A.bound ^ 2, by nlinarith, fun {R s} hR hs hsR i a ha => ?_⟩
  have hR0 : 0 < R := by nlinarith
  by_cases hne : ∃ b, ‖b - a‖ ≤ 1 / R ∧ ρ ((A.chart i).symm b) = c
  swap
  · push Not at hne
    exact ⟨∅, by simp, by simp; positivity, fun b hb hb' => absurd hb' (hne b hb)⟩
  obtain ⟨b₀, hb₀, hb₀c⟩ := hne
  have hBR : A.bound * (1 / R) ≤ A.bound⁻¹ / 32 := by
    rw [mul_one_div, inv_eq_one_div, div_div, div_le_div_iff₀ hR0 (by positivity)]
    nlinarith
  have hR1 : 1 / R ≤ 1 := by
    rw [div_le_one hR0]
    nlinarith
  have hball : closedBall a (1 / R) ⊆ closedBall 0 4 :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have ha' : a ∈ closedBall 0 4 := hball (mem_closedBall_self (by positivity))
  have hlip : ∀ b ∈ closedBall a (1 / R), ‖fderiv ℝ (ρ ∘ (A.chart i).symm) b -
      fderiv ℝ (ρ ∘ (A.chart i).symm) a‖ ≤ A.bound⁻¹ / 32 := fun b hb =>
    (norm_fderiv_comp_symm_sub_le A hρ i ha' (hball hb)).trans
      ((mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hb) hB0.le).trans hBR)
  have hb₀' : b₀ ∈ closedBall a (1 / R) := mem_closedBall_iff_norm.2 hb₀
  have hlow := A.le_norm_fderiv i b₀ (hball hb₀') hb₀c
  have hf (b : ℂ × ℂ) : fderiv ℝ (fun b => ρ ((A.chart i).symm b) - c) b =
      fderiv ℝ (ρ ∘ (A.chart i).symm) b := fderiv_sub_const c
  obtain ⟨Z, hZ, hZc, hZb⟩ := exists_finset_level (f := fun b => ρ ((A.chart i).symm b) - c)
    (c₀ := A.bound⁻¹ / 2) (C := A.bound) (a := a) hs hsR (by positivity)
    (fun b hb => ((contDiffAt_comp_symm A hρ i (hball hb)).differentiableAt (by simp)).sub_const c)
    (by
      have h := norm_sub_norm_le (fderiv ℝ (ρ ∘ (A.chart i).symm) b₀)
        (fderiv ℝ (ρ ∘ (A.chart i).symm) a)
      have h' := hlip b₀ hb₀'
      have hpos : 0 < A.bound⁻¹ := by positivity
      rw [hf]
      linarith)
    (by rw [hf]; exact (A.norm_fderiv_le i a ha').1)
    (fun b hb => by rw [hf, hf]; exact (hlip b hb).trans_eq (by ring))
    (S := {b | ‖b - a‖ ≤ 1 / R ∧ ρ ((A.chart i).symm b) = c})
    (fun b hb => mem_closedBall_iff_norm.2 hb.1)
    fun b hb => by rw [hb.2, sub_self, abs_zero]; positivity
  refine ⟨Z, fun z hz => hZ hz, hZc.trans_eq ?_, fun b hb hb' => hZb b ⟨hb, hb'⟩⟩
  congr 1
  field_simp
  ring

/-- The derivative of the square of the Euclidean norm. -/
def sqNormDeriv (w : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ w.1 ∘L .fst ℝ ℂ ℂ + innerSL ℝ w.2 ∘L .snd ℝ ℂ ℂ)

/-- The square of the Euclidean norm is differentiable. -/
theorem hasFDerivAt_sqNorm (w : ℂ × ℂ) : HasFDerivAt sqNorm (sqNormDeriv w) w := by
  have h := ((hasStrictFDerivAt_norm_sq w.1).hasFDerivAt.comp w hasFDerivAt_fst).add
    ((hasStrictFDerivAt_norm_sq w.2).hasFDerivAt.comp w hasFDerivAt_snd)
  refine (h.congr_of_eventuallyEq (.of_forall fun b => ?_)).congr_fderiv ?_
  · simp [sqNorm, Complex.normSq_eq_norm_sq]
  · ext <;> simp [sqNormDeriv] <;> ring

/-- The derivative of the square of the norm at a point in the direction of the point. -/
theorem sqNormDeriv_self (w : ℂ × ℂ) : sqNormDeriv w w = 2 * sqNorm w := by
  simp [sqNormDeriv, sqNorm, Complex.normSq_eq_norm_sq]
  ring

/-- The derivative of the square of the norm is additive in the point. -/
theorem sqNormDeriv_sub (w w' : ℂ × ℂ) : sqNormDeriv (w - w') = sqNormDeriv w - sqNormDeriv w' := by
  ext <;> simp [sqNormDeriv] <;> ring

/-- The derivative of the square of the norm is bounded by the norm of the point. -/
theorem norm_sqNormDeriv_le (w : ℂ × ℂ) : ‖sqNormDeriv w‖ ≤ 4 * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 := (abs_real_inner_le_norm w.1 v.1).trans (mul_le_mul (norm_fst_le w) (norm_fst_le v)
    (norm_nonneg _) (norm_nonneg _))
  have h2 := (abs_real_inner_le_norm w.2 v.2).trans (mul_le_mul (norm_snd_le w) (norm_snd_le v)
    (norm_nonneg _) (norm_nonneg _))
  have h3 := abs_add_le (inner ℝ w.1 v.1) (inner ℝ w.2 v.2)
  have h4 : sqNormDeriv w v = 2 * (inner ℝ w.1 v.1 + inner ℝ w.2 v.2) := by
    simp [sqNormDeriv]
    ring
  rw [h4, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  linarith

/-- The transition maps are differentiable near a point, with a bounded derivative at the point. -/
theorem hasFDerivAt_transition {i j : Fin A.card} {x : V} (hxi : x ∈ (A.chart i).source)
    (hxj : x ∈ (A.chart j).source) (hi : ‖A.chart i x‖ ≤ 3) (hj : ‖A.chart j x‖ ≤ 3) :
    (∀ b ∈ ball (A.chart i x) A.bound⁻¹, HasFDerivAt (A.chart j ∘ (A.chart i).symm)
      (fderiv ℂ (A.chart j ∘ (A.chart i).symm) b) b) ∧
    ‖fderiv ℂ (A.chart j ∘ (A.chart i).symm) (A.chart i x)‖ ≤ A.bound := by
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound⁻¹ := by positivity
  have htr := A.transition i j x hxi hxj hi hj
  have hsub : ball (A.chart i x) A.bound⁻¹ ⊆ (A.chart i).target := fun b hb => by
    refine A.subset_target i (mem_closedBall_zero_iff.2 ?_)
    have h := norm_le_norm_add_norm_sub' b (A.chart i x)
    have h' := mem_ball_iff_norm.1 hb
    linarith [inv_le_one_of_one_le₀ hB]
  have hd : ∀ b ∈ ball (A.chart i x) A.bound⁻¹, HasFDerivAt (A.chart j ∘ (A.chart i).symm)
      (fderiv ℂ (A.chart j ∘ (A.chart i).symm) b) b := fun b hb =>
    ((differentiableOn_transition i j hsub fun b hb => (htr b (ball_subset_closedBall hb)).1)
      |>.differentiableAt (isOpen_ball.mem_nhds hb)).hasFDerivAt
  refine ⟨hd, (hd _ (mem_ball_self hB0)).le_of_lip' (by positivity) ?_⟩
  filter_upwards [ball_mem_nhds _ hB0] with b hb
  simpa [(A.chart i).left_inv hxi] using (htr b (ball_subset_closedBall hb)).2.1

/-- The derivatives of the transition maps between two charts are inverse to each other. -/
theorem fderiv_transition_apply {i j : Fin A.card} {x : V} (hxi : x ∈ (A.chart i).source)
    (hxj : x ∈ (A.chart j).source) (hi : ‖A.chart i x‖ ≤ 3) (hj : ‖A.chart j x‖ ≤ 3) (v : ℂ × ℂ) :
    fderiv ℂ (A.chart j ∘ (A.chart i).symm) (A.chart i x)
      (fderiv ℂ (A.chart i ∘ (A.chart j).symm) (A.chart j x) v) = v := by
  have hB0 : 0 < A.bound⁻¹ := inv_pos.2 (zero_lt_one.trans_le A.one_le_bound)
  have h1 := (hasFDerivAt_transition A hxi hxj hi hj).1 _ (mem_ball_self hB0)
  have h2 := (hasFDerivAt_transition A hxj hxi hj hi).1 _ (mem_ball_self hB0)
  have hx : (A.chart i ∘ (A.chart j).symm) (A.chart j x) = A.chart i x := by
    simp [(A.chart j).left_inv hxj]
  rw [← hx] at h1
  have h3 := h1.comp _ h2
  have h4 : (A.chart j ∘ (A.chart i).symm) ∘ (A.chart i ∘ (A.chart j).symm) =ᶠ[𝓝 (A.chart j x)]
      id := by
    have h5 : (A.chart j).symm ⁻¹' (A.chart i).source ∈ 𝓝 (A.chart j x) :=
      ((A.chart j).continuousAt_symm ((A.chart j).map_source hxj)).preimage_mem_nhds
        ((A.chart i).open_source.mem_nhds (by rwa [(A.chart j).left_inv hxj]))
    filter_upwards [h5, (A.chart j).open_target.mem_nhds ((A.chart j).map_source hxj)] with w hw hw'
    simp [(A.chart i).left_inv hw, (A.chart j).right_inv hw']
  have h6 := h3.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h4)
  rw [hx] at h6
  exact congrArg (· v) h6

/-- The derivative of the square of the norm of a function changes little if the function and its
derivative do. -/
theorem norm_sqNormDeriv_comp_sub_le (w w₀ : ℂ × ℂ) (L L₀ : ℂ × ℂ →L[ℝ] ℂ × ℂ) :
    ‖sqNormDeriv w ∘L L - sqNormDeriv w₀ ∘L L₀‖ ≤
      4 * ‖w - w₀‖ * ‖L‖ + 4 * ‖w₀‖ * ‖L - L₀‖ := by
  have h : sqNormDeriv w ∘L L - sqNormDeriv w₀ ∘L L₀ =
      sqNormDeriv (w - w₀) ∘L L + sqNormDeriv w₀ ∘L (L - L₀) := by
    rw [sqNormDeriv_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_sqNormDeriv_le _) (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_sqNormDeriv_le _) (norm_nonneg _))))

/-- Near a wall of a chart the square of the norm in the chart has, in another chart, a derivative
that is bounded from above and from below and Lipschitz. -/
theorem exists_hasFDerivAt_wall {i j : Fin A.card} {x : V} (hxi : x ∈ (A.chart i).source)
    (hxj : x ∈ (A.chart j).source) (hi : ‖A.chart i x‖ ≤ 3) (hj : |sqNorm (A.chart j x) - 4| ≤ 1) :
    ∃ f' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ, (∀ b ∈ ball (A.chart i x) A.bound⁻¹,
      HasFDerivAt (fun b => sqNorm (A.chart j ((A.chart i).symm b)) - 4) (f' b) b ∧
        ‖f' b - f' (A.chart i x)‖ ≤ 20 * A.bound ^ 2 * ‖b - A.chart i x‖) ∧
      2 * A.bound⁻¹ ≤ ‖f' (A.chart i x)‖ ∧ ‖f' (A.chart i x)‖ ≤ 12 * A.bound := by
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := zero_lt_one.trans_le hB
  have hw := abs_le.1 hj
  have hw3 : ‖A.chart j x‖ ≤ 3 := (norm_lt_of_sqNorm_le (by linarith)).le
  obtain ⟨hφ, hφB⟩ := hasFDerivAt_transition A hxi hxj hi hw3
  have hψB := (hasFDerivAt_transition A hxj hxi hw3 hi).2
  have hx : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv hxi
  let L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun b =>
    (fderiv ℂ (A.chart j ∘ (A.chart i).symm) b).restrictScalars ℝ
  have hL : ‖L (A.chart i x)‖ ≤ A.bound := (ContinuousLinearMap.norm_restrictScalars _).trans_le hφB
  refine ⟨fun b => sqNormDeriv (A.chart j ((A.chart i).symm b)) ∘L L b, fun b hb => ⟨?_, ?_⟩,
    ?_, ?_⟩
  · exact ((hasFDerivAt_sqNorm _).comp b ((hφ b hb).restrictScalars ℝ)).sub_const 4
  · obtain ⟨-, h1, h2⟩ := A.transition i j x hxi hxj hi hw3 b (ball_subset_closedBall hb)
    have h3 : A.bound * ‖b - A.chart i x‖ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hb).le hB0.le
      rwa [mul_inv_cancel₀ hB0.ne'] at h
    have h4 : ‖L b - L (A.chart i x)‖ ≤ A.bound * ‖b - A.chart i x‖ := by
      have h : L b - L (A.chart i x) = (fderiv ℂ (A.chart j ∘ (A.chart i).symm) b -
        fderiv ℂ (A.chart j ∘ (A.chart i).symm) (A.chart i x)).restrictScalars ℝ := rfl
      rw [h, ContinuousLinearMap.norm_restrictScalars]
      exact h2
    have h5 : ‖L b‖ ≤ 2 * A.bound := by
      linarith [norm_le_norm_add_norm_sub' (L b) (L (A.chart i x))]
    refine (norm_sqNormDeriv_comp_sub_le _ _ _ _).trans ?_
    rw [hx]
    calc _ ≤ 4 * (A.bound * ‖b - A.chart i x‖) * (2 * A.bound) +
          4 * 3 * (A.bound * ‖b - A.chart i x‖) := by gcongr
      _ ≤ _ := by
          linarith [mul_le_mul_of_nonneg_right hB
            (mul_nonneg hB0.le (norm_nonneg (b - A.chart i x)))]
  · rw [← div_eq_mul_inv, div_le_iff₀ hB0]
    have h1 := ContinuousLinearMap.le_opNorm_of_le (sqNormDeriv (A.chart j x) ∘L L (A.chart i x))
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ hψB hw3)
    have h2 : (sqNormDeriv (A.chart j x) ∘L L (A.chart i x))
        (fderiv ℂ (A.chart i ∘ (A.chart j).symm) (A.chart j x) (A.chart j x)) =
          2 * sqNorm (A.chart j x) :=
      (congrArg (sqNormDeriv (A.chart j x)) (fderiv_transition_apply A hxi hxj hi hw3 _)).trans
        (sqNormDeriv_self _)
    rw [h2] at h1
    have h3 := (le_abs_self _).trans h1
    simp only [hx]
    linarith
  · simp only [hx]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_sqNormDeriv_le _) hL
      (norm_nonneg _) (by positivity)).trans ?_)
    nlinarith

/-- The wall of a chart in a small ball of another one is covered by few smaller balls. -/
theorem exists_finset_wall :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R T s : ℝ}, C ≤ R → 0 < s → s ≤ 1 / R → C / s ≤ T →
      ∀ (i j : Fin A.card) (a : ℂ × ℂ), ‖a‖ ≤ 1 → ∃ Z : Finset (ℂ × ℂ),
        (∀ z ∈ Z, ‖z - a‖ ≤ 1 / R) ∧ (Z.card : ℝ) ≤ (C / (R * s)) ^ 3 ∧
        ∀ b, ‖b - a‖ ≤ 1 / R → (A.chart i).symm b ∈ (A.chart j).source →
          |sqNorm (A.chart j ((A.chart i).symm b)) - 4| ≤ 2 / T → ∃ z ∈ Z, ‖b - z‖ ≤ s := by
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := by linarith
  have hB1 : A.bound ≤ A.bound ^ 3 := le_self_pow₀ hB (by norm_num)
  have hB2 : A.bound ^ 2 ≤ A.bound ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  refine ⟨1300 * A.bound ^ 3, by linarith, fun {R T s} hR hs hsR hT i j a ha => ?_⟩
  have hR0 : 0 < R := (mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le hB) _)).trans_le hR
  by_cases hne : ∃ b₀, ‖b₀ - a‖ ≤ 1 / R ∧ (A.chart i).symm b₀ ∈ (A.chart j).source ∧
    |sqNorm (A.chart j ((A.chart i).symm b₀)) - 4| ≤ 2 / T
  swap
  · push Not at hne
    exact ⟨∅, by simp, by simp; positivity, fun b h1 h2 h3 => absurd h3 (hne b h1 h2).not_ge⟩
  obtain ⟨b₀, hb₀, hb₀j, hb₀T⟩ := hne
  -- the constants
  have hT0 : 0 < T := (by positivity : 0 < 1300 * A.bound ^ 3 / s).trans_le hT
  have hTs : 2 / T ≤ A.bound⁻¹ * s / 64 := by
    rw [div_le_iff₀ hs] at hT
    rw [div_le_div_iff₀ hT0 (by norm_num), ← mul_le_mul_iff_right₀ hB0]
    calc A.bound * (2 * 64) ≤ T * s := by linarith
      _ = _ := by field_simp
  have hinv0 : 0 < A.bound⁻¹ := by positivity
  have hinv : A.bound⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
  have hBR : A.bound ^ 2 * (1 / R) ≤ A.bound⁻¹ / 1300 := by
    rw [mul_one_div, div_le_div_iff₀ hR0 (by norm_num), ← mul_le_mul_iff_right₀ hB0]
    calc A.bound * (A.bound ^ 2 * 1300) ≤ R := by linarith
      _ = _ := by field_simp
  have hR1 : 1 / R ≤ A.bound⁻¹ / 1300 :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)).trans hBR
  have hs1 : A.bound⁻¹ * s ≤ 1 := mul_le_one₀ hinv hs.le (by linarith)
  -- the derivatives
  have hball : closedBall a (1 / R) ⊆ closedBall 0 4 :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have hb₀t := A.subset_target i (hball (mem_closedBall_iff_norm.2 hb₀))
  have hx := (A.chart i).right_inv hb₀t
  obtain ⟨f', hf', hlow, hup⟩ := exists_hasFDerivAt_wall A ((A.chart i).map_target hb₀t) hb₀j
    (by rw [hx]; linarith [norm_le_norm_add_norm_sub' b₀ a]) (by linarith)
  rw [hx] at hf' hlow hup
  have hd : ∀ b ∈ closedBall a (1 / R), ‖b - b₀‖ ≤ 2 * (1 / R) := fun b hb => by
    have h := norm_sub_le_norm_sub_add_norm_sub b a b₀
    rw [norm_sub_rev a] at h
    linarith [mem_closedBall_iff_norm.1 hb]
  have hd' : ∀ b ∈ closedBall a (1 / R), b ∈ ball b₀ A.bound⁻¹ := fun b hb =>
    mem_ball_iff_norm.2 (by linarith [hd b hb])
  have hosc : ∀ b ∈ closedBall a (1 / R), ‖f' b - f' b₀‖ ≤ A.bound⁻¹ / 32 := fun b hb => by
    have h := mul_le_mul_of_nonneg_left (hd b hb) (by positivity : 0 ≤ 20 * A.bound ^ 2)
    linarith [(hf' b (hd' b hb)).2]
  have haa : a ∈ closedBall a (1 / R) := mem_closedBall_self (by positivity)
  have hfd : ∀ b ∈ closedBall a (1 / R),
      fderiv ℝ (fun b => sqNorm (A.chart j ((A.chart i).symm b)) - 4) b = f' b := fun b hb =>
    (hf' b (hd' b hb)).1.fderiv
  obtain ⟨Z, hZ, hZc, hZb⟩ := exists_finset_level
    (f := fun b => sqNorm (A.chart j ((A.chart i).symm b)) - 4) (c₀ := A.bound⁻¹)
    (C := 13 * A.bound) (a := a) hs hsR hinv0 (fun b hb => (hf' b (hd' b hb)).1.differentiableAt)
    (by
      rw [hfd a haa]
      linarith [norm_le_norm_add_norm_sub (f' a) (f' b₀), hosc a haa])
    (by
      rw [hfd a haa]
      linarith [norm_le_norm_add_norm_sub' (f' a) (f' b₀), hosc a haa])
    (fun b hb => by
      rw [hfd a haa, hfd b hb]
      have h := norm_sub_le_norm_sub_add_norm_sub (f' b) (f' b₀) (f' a)
      rw [norm_sub_rev (f' b₀)] at h
      linarith [hosc a haa, hosc b hb])
    (S := {b | ‖b - a‖ ≤ 1 / R ∧ (A.chart i).symm b ∈ (A.chart j).source ∧
      |sqNorm (A.chart j ((A.chart i).symm b)) - 4| ≤ 2 / T})
    (fun b hb => mem_closedBall_iff_norm.2 hb.1) fun b hb => hb.2.2.trans hTs
  refine ⟨Z, fun z hz => (hZ hz).1, hZc.trans (pow_le_pow_left₀ (by positivity) ?_ 3),
    fun b h1 h2 h3 => hZb b ⟨h1, h2, h3⟩⟩
  calc 100 * (13 * A.bound / A.bound⁻¹) * (1 / R / s) = 1300 * A.bound ^ 2 / (R * s) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

end FurtherProofs.ContactClass.Stein
