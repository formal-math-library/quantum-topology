/-
Square integrable solutions of the equation on the cylinder with small weights.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.SquareSolutions

/-!
# Square integrable solutions with small weights

Let the equation `v' + A v + B(t) v = f` be onto on the bounded paths, and let the eigenvalues at
its ends have at least the distance `μ` from zero.  With weights which grow at the ends like
`exp (a |t|)` and `exp (b |t|)`, for `a, b < μ`, the right sides with compact support have solutions
which are bounded by them in square mean.

## Main definition

* `FarTopology.InstantonClosed.Cylinder.smallWeight a b`: the exponent of the weight.

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasSquareSolutions_smallWeight`,
  `FarTopology.InstantonClosed.Cylinder.HasSquareSolutions.exists_isWeak`: **the solutions.**
-/

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A smooth function which is near `a |t|` for early and near `b |t|` for late times. -/
def smallWeight (a b t : ℝ) : ℝ := (b - a) / 2 * t + weightLog ((a + b) / 2) t

/-- The rate of the weight. -/
def smallRate (a b t : ℝ) : ℝ := (b - a) / 2 + (a + b) / 2 * tanh t

/-- The derivative of the exponent. -/
theorem hasDerivAt_smallWeight (a b t : ℝ) : HasDerivAt (smallWeight a b) (smallRate a b t) t := by
  exact (((hasDerivAt_id t).const_mul ((b - a) / 2)).fun_add
    (hasDerivAt_weightLog ((a + b) / 2) t)).congr_deriv (by rw [mul_one, smallRate])

/-- The rate is continuous. -/
theorem continuous_smallRate (a b : ℝ) : Continuous (smallRate a b) := by
  have h : Continuous tanh :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh t).continuousAt
  exact continuous_const.add (continuous_const.mul h)

variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

/-- The rate is bounded. -/
theorem abs_smallRate_le (t : ℝ) : |smallRate a b t| ≤ a + b := by
  have h := abs_le.1 (abs_tanh_lt_one t).le
  rw [smallRate]
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The exponent is at most that of the exponentials. -/
theorem smallWeight_le (t : ℝ) : smallWeight a b t ≤ max (-a * t) (b * t) := by
  have h := weightLog_le (r := (a + b) / 2) (by positivity) t
  rw [smallWeight]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht] at h
    exact le_max_of_le_left (by linarith)
  · rw [abs_of_nonneg ht] at h
    exact le_max_of_le_right (by linarith)

/-- The exponent is near to that of the exponentials. -/
theorem max_le_smallWeight (t : ℝ) :
    max (-a * t) (b * t) ≤ smallWeight a b t + (a + b) / 2 * log 2 := by
  have h := sub_le_weightLog (r := (a + b) / 2) (by positivity) t
  rw [smallWeight]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht] at h
    exact max_le (by linarith) (by nlinarith)
  · rw [abs_of_nonneg ht] at h
    exact max_le (by nlinarith) (by linarith)

omit ha hb

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {i A : S →ₗ[ℝ] H} (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫)
  {B : ℝ →ᵇ (H →L[ℝ] H)} {κ C μ : ℝ} (hκ : 0 < κ)
  {ι : Type*} {u : HilbertBasis ι ℝ H} {e : ι → S} {lam : ι → ℝ} {Bp : H →L[ℝ] H}
  (hBps : ∀ x y, ⟪Bp x, y⟫ = ⟪x, Bp y⟫) (hie : ∀ k, i (e k) = u k)
  (hAe : ∀ k, A (e k) + Bp (u k) = lam k • u k)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (hlam : ∀ k, μ ≤ |lam k|)
  (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
  {ι' : Type*} {u' : HilbertBasis ι' ℝ H} {e' : ι' → S} {lam' : ι' → ℝ} {Bm : H →L[ℝ] H}
  (hBms : ∀ x y, ⟪Bm x, y⟫ = ⟪x, Bm y⟫) (hie' : ∀ k, i (e' k) = u' k)
  (hAe' : ∀ k, A (e' k) + Bm (u' k) = lam' k • u' k)
  (hfin' : ∀ N, ∃ F : Finset ι', ∀ k ∉ F, N ≤ |lam' k|) (hlam' : ∀ k, μ ≤ |lam' k|)
  (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))

omit [CompleteSpace H] in
/-- A shifted end. -/
private theorem shiftedEnd (hAe : ∀ k, A (e k) + Bp (u k) = lam k • u k) (c : ℝ) (k : ι) :
    A (e k) + (Bp - c • ContinuousLinearMap.id ℝ H) (u k) = (lam k - c) • u k := by
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul, ← hAe]
  abel

include hsymm hκ hBps hie hAe hfin hlam hBp hBms hie' hAe' hfin' hlam' hBm in
/-- **Solutions with small weights.** -/
theorem hasSquareSolutions_smallWeight (h : rightHandSides i A B = ⊤) {a b : ℝ} (ha : 0 ≤ a)
    (ha' : a < μ) (hb : 0 ≤ b) (hb' : b < μ) :
    HasSquareSolutions i A fun t => B t - smallRate a b t • ContinuousLinearMap.id ℝ H := by
  have hμ : 0 < μ := ha.trans_lt ha'
  have hφc : Continuous (smallWeight a b) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_smallWeight a b t).continuousAt
  have hdc := continuous_smallRate a b
  have hid (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ H‖ ≤ |c| :=
    (norm_smul_le c (ContinuousLinearMap.id ℝ H)).trans
      (mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le)
  let T : ℝ →ᵇ (H →L[ℝ] H) := .ofNormedAddCommGroup
    (fun t => smallRate a b t • ContinuousLinearMap.id ℝ H) (by fun_prop) (a + b)
    fun t => (hid _).trans (abs_smallRate_le ha hb t)
  -- the weighted equation is onto
  have htop : rightHandSides i A (B - T) = ⊤ := Submodule.eq_top_iff'.2 fun g => by
    have hw0 (t : ℝ) : -((a + b) / 2 * log 2) ≤ smallWeight a b t := by
      have h1 : 0 ≤ max (-a * t) (b * t) := by
        rcases le_total t 0 with ht | ht
        exacts [le_max_of_le_left (by nlinarith), le_max_of_le_right (by positivity)]
      linarith [max_le_smallWeight ha hb t]
    have hf (t : ℝ) : ‖exp (-smallWeight a b t) • g t‖ ≤
        exp ((a + b) / 2 * log 2) * ‖g‖ * exp (-max (-a * t) (b * t)) := by
      rw [norm_smul, norm_of_nonneg (exp_pos _).le, mul_right_comm, ← exp_add]
      exact mul_le_mul (exp_le_exp.2 (by linarith [max_le_smallWeight ha hb t]))
        (g.norm_coe_le_norm t) (norm_nonneg _) (exp_pos _).le
    let f : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => exp (-smallWeight a b t) • g t)
      (by fun_prop) (exp ((a + b) / 2 * log 2) * ‖g‖) fun t => by
        rw [norm_smul, norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul (exp_le_exp.2 (by linarith [hw0 t])) (g.norm_coe_le_norm t)
          (norm_nonneg _) (exp_pos _).le
    obtain ⟨x, hx⟩ : f ∈ rightHandSides i A B := h ▸ Submodule.mem_top
    obtain ⟨C₁, hC₁⟩ := exists_norm_le_exp_of_gap_atTop
      (isEndGap_of_eigenbasis hie hAe hsymm hBps hfin hμ 0 (by simpa using hlam)) hκ B.continuous hx
      f.continuous x.continuous (s := 0) (r := b) (by simpa) (by simpa [abs_of_nonneg hb]) hBp
      (C := ‖x‖) (fun t _ => by simpa using x.norm_coe_le_norm t) fun t ht =>
        (hf t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
          linarith [le_max_right (-a * t) (b * t)])) (by positivity))
    obtain ⟨C₂, hC₂⟩ := exists_norm_le_exp_of_gap_atBot
      (isEndGap_of_eigenbasis hie' hAe' hsymm hBms hfin' hμ 0 (by simpa using hlam')) hκ
      B.continuous hx f.continuous x.continuous (s := 0) (r := -a) (by simpa)
      (by simpa [abs_of_nonneg ha]) hBm
      (C := ‖x‖) (fun t _ => by simpa using x.norm_coe_le_norm t) fun t ht =>
        (hf t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
          linarith [le_max_left (-a * t) (b * t)])) (by positivity))
    have hv (t : ℝ) : ‖exp (smallWeight a b t) • x t‖ ≤ max |C₁| |C₂| := by
      rw [norm_smul, norm_of_nonneg (exp_pos _).le]
      have hle := smallWeight_le ha hb t
      rcases le_total t 0 with ht | ht
      · rw [max_eq_left (by nlinarith)] at hle
        refine (mul_le_mul (exp_le_exp.2 hle) ((hC₂ t ht).trans (mul_le_mul_of_nonneg_right
          (le_abs_self C₂) (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le).trans ?_
        rw [mul_left_comm, ← exp_add, show -a * t + - -a * t = 0 by ring, exp_zero, mul_one]
        exact le_max_right _ _
      · rw [max_eq_right (by nlinarith)] at hle
        refine (mul_le_mul (exp_le_exp.2 hle) ((hC₁ t ht).trans (mul_le_mul_of_nonneg_right
          (le_abs_self C₁) (exp_pos _).le)) (norm_nonneg _) (exp_pos _).le).trans ?_
        rw [mul_left_comm, ← exp_add, show b * t + -b * t = 0 by ring, exp_zero, mul_one]
        exact le_max_left _ _
    have hw := hx.expSmul (hasDerivAt_smallWeight a b)
    have hg : (fun t => exp (smallWeight a b t) • f t) = g := funext fun t => by
      change exp (smallWeight a b t) • exp (-smallWeight a b t) • g t = g t
      rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
    rw [hg] at hw
    exact ⟨.ofNormedAddCommGroup (fun t => exp (smallWeight a b t) • x t) (by fun_prop) _ hv, hw⟩
  have habs (c x : ℝ) : |x - c| ≥ |x| - |c| := abs_sub_abs_le_abs_sub x c
  refine hasSquareSolutions_of_ends (B := B - T) (κ := min κ 2) (C := |C| + (a + b))
    (Bp := Bp - b • ContinuousLinearMap.id ℝ H) (Bm := Bm - (-a) • ContinuousLinearMap.id ℝ H)
    (lt_min hκ two_pos) (fun t ht => ?_) (fun t ht => ?_)
    (hasSquareSolutions_const hie (shiftedEnd hAe b) hsymm
      (fun x y => by simp [inner_sub_left, inner_sub_right, hBps, real_inner_smul_left,
        real_inner_smul_right])
      (fun N => (hfin (N + |b|)).imp fun F hF k hk => by linarith [hF k hk, habs b (lam k)])
      (sub_pos.2 hb') fun k => by
        have := habs b (lam k)
        rw [abs_of_nonneg hb] at this
        linarith [hlam k])
    (hasSquareSolutions_const hie' (shiftedEnd hAe' (-a)) hsymm
      (fun x y => by simp [inner_add_left, inner_add_right, hBms, real_inner_smul_left,
        real_inner_smul_right])
      (fun N => (hfin' (N + |-a|)).imp fun F hF k hk => by linarith [hF k hk, habs (-a) (lam' k)])
      (sub_pos.2 ha') fun k => by
        have := habs (-a) (lam' k)
        rw [abs_neg, abs_of_nonneg ha] at this
        linarith [hlam' k]) htop
  · have h1 : (B - T) t - (Bp - b • ContinuousLinearMap.id ℝ H) =
        (B t - Bp) - (smallRate a b t - b) • ContinuousLinearMap.id ℝ H := by
      change B t - smallRate a b t • ContinuousLinearMap.id ℝ H - _ = _
      module
    have h2 : smallRate a b t - b = (a + b) / 2 * (tanh t - 1) := by rw [smallRate]; ring
    rw [h1, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((hBp t ht).trans (mul_le_mul (le_abs_self C)
      (exp_le_exp.2 (by nlinarith [min_le_left κ 2])) (exp_pos _).le (abs_nonneg C)))
      ((hid _).trans ?_))
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left abs_tanh_sub_one_le (by positivity)).trans ?_
    have h3 : exp (-2 * t) ≤ exp (-min κ 2 * t) := exp_le_exp.2 (by nlinarith [min_le_right κ 2])
    nlinarith [mul_le_mul_of_nonneg_left h3 (add_nonneg ha hb)]
  · have h1 : (B - T) t - (Bm - (-a) • ContinuousLinearMap.id ℝ H) =
        (B t - Bm) - (smallRate a b t + a) • ContinuousLinearMap.id ℝ H := by
      change B t - smallRate a b t • ContinuousLinearMap.id ℝ H - _ = _
      module
    have h2 : smallRate a b t + a = (a + b) / 2 * (tanh t + 1) := by rw [smallRate]; ring
    rw [h1, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((hBm t ht).trans (mul_le_mul (le_abs_self C)
      (exp_le_exp.2 (by nlinarith [min_le_left κ 2])) (exp_pos _).le (abs_nonneg C)))
      ((hid _).trans ?_))
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left abs_tanh_add_one_le (by positivity)).trans ?_
    have h3 : exp (2 * t) ≤ exp (min κ 2 * t) := exp_le_exp.2 (by nlinarith [min_le_right κ 2])
    nlinarith [mul_le_mul_of_nonneg_left h3 (add_nonneg ha hb)]

omit [CompleteSpace H] in
/-- The solutions without the weight in the equation. -/
theorem HasSquareSolutions.exists_isWeak {B : ℝ → H →L[ℝ] H} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : HasSquareSolutions i A fun t => B t - smallRate a b t • ContinuousLinearMap.id ℝ H) :
    ∃ N, 0 ≤ N ∧ ∀ f : ℝ →ᵇ H, HasCompactSupport f → ∃ x : ℝ →ᵇ H, IsWeak i A B f x ∧
      Integrable (fun t => exp (smallWeight a b t) ^ 2 * ‖x t‖ ^ 2) ∧
      ∫ t, exp (smallWeight a b t) ^ 2 * ‖x t‖ ^ 2 ≤
        N * ∫ t, exp (smallWeight a b t) ^ 2 * ‖f t‖ ^ 2 := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, fun f hs => ?_⟩
  have hφc : Continuous (smallWeight a b) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_smallWeight a b t).continuousAt
  have hfs : HasCompactSupport fun t => exp (smallWeight a b t) • f t := hs.smul_left
  obtain ⟨R, hR⟩ := hfs.exists_bound_of_continuous (by fun_prop)
  obtain ⟨v, hv, hvi, -, hvm⟩ := h (.ofNormedAddCommGroup _ (by fun_prop) R hR) hfs
  have hx (t : ℝ) : ‖exp (-smallWeight a b t) • v t‖ ≤ exp ((a + b) / 2 * log 2) * ‖v‖ := by
    have h1 : 0 ≤ max (-a * t) (b * t) := by
      rcases le_total t 0 with ht | ht
      exacts [le_max_of_le_left (by nlinarith), le_max_of_le_right (by positivity)]
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (exp_le_exp.2 (by linarith [max_le_smallWeight ha hb t]))
      (v.norm_coe_le_norm t) (norm_nonneg _) (exp_pos _).le
  have h1 (t : ℝ) :
      exp (smallWeight a b t) ^ 2 * ‖exp (-smallWeight a b t) • v t‖ ^ 2 = ‖v t‖ ^ 2 := by
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, mul_pow, ← mul_assoc, ← mul_pow, ← exp_add,
      add_neg_cancel, exp_zero, one_pow, one_mul]
  refine ⟨.ofNormedAddCommGroup _ (by fun_prop) _ hx,
    IsWeak.of_expSmul (hasDerivAt_smallWeight a b) ?_, (integrable_congr (.of_forall h1)).2 hvi, ?_⟩
  · have h2 : (fun t => exp (smallWeight a b t) • exp (-smallWeight a b t) • v t) = v :=
      funext fun t => by rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
    exact (congrArg (IsWeak i A _ _) h2).mpr hv
  · refine (integral_congr_ae (.of_forall h1)).trans_le (hvm.trans_eq (congrArg _
      (integral_congr_ae (.of_forall fun t => ?_))))
    change ‖exp (smallWeight a b t) • f t‖ ^ 2 = _
    rw [norm_smul, norm_of_nonneg (exp_pos _).le, mul_pow]

end FarTopology.InstantonClosed.Cylinder
