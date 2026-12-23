/-
Square integrable solutions of the equation on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OntoOpen
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.VelocityOperator
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator.SquareGreen

/-!
# Square integrable solutions

Let the term `B(t)` of the equation `v' + A v + B(t) v = f` converge exponentially at both ends of
the line, and let the equations at the ends have no kernel.  If each bounded right side has a
bounded solution, then each right side with compact support has a solution which is bounded by it in
square mean.  For the solutions at the ends, cut off, leave a decaying error, which is bounded in
each point by the square integral.

## Main definition

* `FarTopology.InstantonClosed.Cylinder.HasSquareSolutions i A B`: the solutions.

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasSquareSolutions_const`: constant coefficients.
* `FarTopology.InstantonClosed.Cylinder.hasSquareSolutions_of_ends`: **the theorem.**
-/

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- The weight is at most the exponential. -/
theorem weightLog_le {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : weightLog r t ≤ r * |t| := by
  refine mul_le_mul_of_nonneg_left ((log_le_log (cosh_pos t) ?_).trans_eq (log_exp |t|)) hr
  rw [← cosh_abs, cosh_eq]
  linarith [exp_le_exp.2 (neg_le_self (abs_nonneg t))]

/-- The weight is at least half of the exponential. -/
theorem sub_le_weightLog {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : r * |t| - r * log 2 ≤ weightLog r t := by
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [sub_le_iff_le_add, ← log_mul (cosh_pos t).ne' two_ne_zero, ← log_exp |t|]
  refine log_le_log (exp_pos _) ?_
  rw [← cosh_abs, cosh_eq]
  linarith [exp_pos (-|t|)]

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i A : S →ₗ[ℝ] H}

variable (i A) in
/-- The right sides with compact support have solutions which are bounded by their square
integrals, in each point and in square mean. -/
def HasSquareSolutions (B : ℝ → H →L[ℝ] H) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ f : ℝ →ᵇ H, HasCompactSupport f → ∃ v : ℝ →ᵇ H, IsWeak i A B f v ∧
    Integrable (fun t => ‖v t‖ ^ 2) ∧ (∀ t, ‖v t‖ ^ 2 ≤ K * ∫ s, ‖f s‖ ^ 2) ∧
    ∫ t, ‖v t‖ ^ 2 ≤ K * ∫ t, ‖f t‖ ^ 2

/-- A path with compact support decays. -/
theorem isDecayingPath_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E}
    (hf : Continuous f) (hs : HasCompactSupport f) (κ : ℝ) : IsDecayingPath κ f := by
  obtain ⟨C, hC⟩ := (hs.smul_left (f := fun t => exp (κ * |t|))).exists_bound_of_continuous
    (by fun_prop : Continuous fun t => exp (κ * |t|) • f t)
  refine ⟨C, fun t => ?_⟩
  have h : ‖exp (κ * |t|) • f t‖ ≤ C := hC t
  rw [norm_smul, norm_of_nonneg (exp_pos _).le] at h
  rwa [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]

/-- **Constant coefficients** without a kernel. -/
theorem hasSquareSolutions_const [CompleteSpace H] {ι : Type*} {b : HilbertBasis ι ℝ H}
    {lam : ι → ℝ} {e : ι → S} {B₀ : H →L[ℝ] H} (hie : ∀ k, i (e k) = b k)
    (hAe : ∀ k, A (e k) + B₀ (b k) = lam k • b k) (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫)
    (hB₀ : ∀ x y, ⟪B₀ x, y⟫ = ⟪x, B₀ y⟫) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
    {μ : ℝ} (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|) : HasSquareSolutions i A fun _ => B₀ := by
  have : Countable ι := by
    choose F hF using fun n : ℕ => hfin n
    refine countable_univ_iff.1 ((countable_iUnion fun n => (F n).countable_toSet).mono
      fun k _ => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt |lam k|
    exact mem_iUnion.2 ⟨n, of_not_not fun h' => (hn.trans_le (hF n k h')).false⟩
  have hg : IsEndGap i A B₀ μ := by
    simpa using isEndGap_of_eigenbasis hie hAe hsymm hB₀ hfin hμ 0 (by simpa using hlam)
  obtain ⟨G, hG⟩ := hg.exists_end 0 (by simpa using hμ)
  rw [zero_smul, add_zero] at hG
  refine ⟨μ⁻¹ + (μ ^ 2)⁻¹, by positivity, fun f hf => ⟨G f, hG.isWeak f, ?_⟩⟩
  have hfd := isDecayingPath_of_hasCompactSupport f.continuous hf (μ / 2)
  have hvd := hg.isDecayingPath hG (half_pos hμ).le (half_lt_self hμ) hfd
  have hsol : IsSolution b lam f (G f) := fun k t => by
    have := hG.isWeak f (e k) t
    simp only [hie] at this
    simp only [real_inner_comm _ (b k)]
    refine this.congr_deriv ?_
    rw [hB₀, sub_sub, ← inner_add_right, hAe, real_inner_smul_right]
  have h0 : 0 ≤ ∫ t, ‖f t‖ ^ 2 := integral_nonneg fun t => sq_nonneg _
  refine ⟨hvd.integrable_norm_sq (half_pos hμ), fun t => ?_, ?_⟩
  · have h := hsol.mul_norm_sq_le (half_pos hμ) hfd hvd hlam t
    rw [add_mul]
    exact ((le_inv_mul_iff₀ hμ).2 h).trans (le_add_of_nonneg_right (by positivity))
  · have h := hsol.mul_integral_norm_sq_le (half_pos hμ) hfd hvd hμ.le hlam
    rw [add_mul]
    exact ((le_inv_mul_iff₀ (by positivity)).2 h).trans (le_add_of_nonneg_left (by positivity))

/-- Solutions for all bounded right sides may be chosen with one bound. -/
theorem exists_isWeak_norm_le [CompleteSpace H] {B : ℝ →ᵇ (H →L[ℝ] H)}
    (h : rightHandSides i A B = ⊤) :
    ∃ C, ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i A B f v ∧ ‖v‖ ≤ C * ‖f‖ := by
  have : CompleteSpace (weakGraph i (fun _ => A) B) :=
    (isClosed_weakGraph (fun _ => continuous_const) B).completeSpace_coe
  obtain ⟨C, -, hC⟩ := (graphMap i (fun _ => A) B).exists_preimage_norm_le
    (LinearMap.range_eq_top.1 (range_graphMap.trans ((pathRightHandSides_const ..).trans h)))
  exact ⟨C, fun f => let ⟨x, hx, hx'⟩ := hC f
    ⟨x.1.2, hx ▸ x.2, (le_max_right _ _).trans hx'⟩⟩

variable {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {κ C : ℝ}

/-- The solutions at the ends, cut off, leave a decaying error. -/
private theorem exists_error (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t)) :
    ∃ L, 0 ≤ L ∧ ∀ f x y : ℝ →ᵇ H, IsWeak i A (fun _ => Bp) f x → IsWeak i A (fun _ => Bm) f y →
      ∃ u s : ℝ →ᵇ H, IsWeak i A B (f + s) u ∧ (∀ t, ‖u t‖ ≤ ‖x t‖ + ‖y t‖) ∧
        ∀ t, ‖s t‖ ≤ L * exp (-κ * |t|) * (‖x t‖ + ‖y t‖) := by
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep 0
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hBp 0 le_rfl)
  set L := C + (‖B‖ + ‖Bm‖ + Cd) * exp κ
  refine ⟨L, by positivity, fun f x y hx hy => ?_⟩
  have hχa (t : ℝ) : |χ t| ≤ 1 := abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩
  have hχb (t : ℝ) : |1 - χ t| ≤ 1 := abs_le.2 ⟨by linarith [(hχ01 t).2], by linarith [(hχ01 t).1]⟩
  have hmul {c : ℝ} (hc : |c| ≤ 1) (z : H) : ‖c • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hdmul (t : ℝ) (z : H) : ‖d t • z‖ ≤ Cd * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hdC t) (norm_nonneg _)
  set u : ℝ → H := fun t => χ t • x t + (1 - χ t) • y t
  set s : ℝ → H := fun t => χ t • (B t - Bp) (x t) + d t • x t +
    ((1 - χ t) • (B t - Bm) (y t) + (-d t) • y t)
  have hu (t : ℝ) : ‖u t‖ ≤ ‖x t‖ + ‖y t‖ :=
    (norm_add_le _ _).trans (add_le_add (hmul (hχa t) _) (hmul (hχb t) _))
  have hs (t : ℝ) : ‖s t‖ ≤ L * exp (-κ * |t|) * (‖x t‖ + ‖y t‖) := by
    have h1 (z : H) (ht : 0 ≤ t) : ‖(B t - Bp) z‖ ≤ C * exp (-κ * |t|) * ‖z‖ := by
      rw [abs_of_nonneg ht]
      exact (B t - Bp).le_of_opNorm_le (hBp t ht) z
    have h2 (z : H) (ht : t ≤ 0) : ‖(B t - Bm) z‖ ≤ C * exp (-κ * |t|) * ‖z‖ := by
      rw [abs_of_nonpos ht, neg_mul_neg]
      exact (B t - Bm).le_of_opNorm_le (hBm t ht) z
    have hCL : C ≤ L := le_add_of_nonneg_right (by positivity)
    have h3 (z : H) : C * exp (-κ * |t|) * ‖z‖ ≤ L * exp (-κ * |t|) * ‖z‖ := by gcongr
    rcases lt_or_ge t 0 with ht | ht
    · simp only [s, hχ0 t ht.le, hd0 t (.inl ht), zero_smul, neg_zero, add_zero, zero_add, sub_zero,
        one_smul]
      exact (h2 _ ht.le).trans ((h3 _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)))
    rcases lt_or_ge 1 t with ht' | ht'
    · simp only [s, hχ1 t (by linarith), hd0 t (.inr (by linarith)), zero_smul, neg_zero, add_zero,
        sub_self, one_smul]
      exact (h1 _ ht).trans ((h3 _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)))
    have h4 : 1 ≤ exp κ * exp (-κ * |t|) := by
      rw [← exp_add, one_le_exp_iff, abs_of_nonneg ht]
      nlinarith
    have h5 : ‖B t - Bm‖ ≤ ‖B‖ + ‖Bm‖ :=
      (norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm t) le_rfl)
    have h6 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((hmul (hχa t) _).trans (h1 (x t) ht)) (hdmul t (x t)))) ((norm_add_le _ _).trans (add_le_add
        ((hmul (hχb t) _).trans ((B t - Bm).le_of_opNorm_le h5 (y t)))
          ((congrArg norm (neg_smul _ _)).trans (norm_neg _) |>.trans_le (hdmul t (y t))))))
    refine h6.trans ?_
    have h7 : L * exp (-κ * |t|) =
        C * exp (-κ * |t|) + (‖B‖ + ‖Bm‖ + Cd) * (exp κ * exp (-κ * |t|)) := by ring
    rw [h7]
    have h8 : 0 ≤ C * exp (-κ * |t|) := by positivity
    have h9 (c z : ℝ) (hc : 0 ≤ c) (hz : 0 ≤ z) : c * z ≤ c * (exp κ * exp (-κ * |t|)) * z :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc h4) hz
    nlinarith [h9 Cd ‖x t‖ hCd (norm_nonneg _), h9 Cd ‖y t‖ hCd (norm_nonneg _),
      h9 (‖B‖ + ‖Bm‖) ‖y t‖ (by positivity) (norm_nonneg _), mul_nonneg h8 (norm_nonneg (y t)),
      mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg B) (norm_nonneg Bm))
        (zero_le_one.trans h4)) (norm_nonneg (x t))]
  have huc : Continuous u := by fun_prop
  have hsc : Continuous s := by fun_prop
  refine ⟨.ofNormedAddCommGroup u huc (‖x‖ + ‖y‖) fun t => (hu t).trans
    (add_le_add (x.norm_coe_le_norm t) (y.norm_coe_le_norm t)),
    .ofNormedAddCommGroup s hsc (L * (‖x‖ + ‖y‖)) fun t => (hs t).trans ?_, ?_, hu, hs⟩
  · refine mul_le_mul (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_))
      (add_le_add (x.norm_coe_le_norm t) (y.norm_coe_le_norm t)) (by positivity) (by positivity)
    nlinarith [abs_nonneg t]
  · convert ((hx.change B).timeSmul hχ).add ((hy.change B).timeSmul (d := fun t => -d t) fun t => by
      simpa using (hχ t).const_sub 1) using 1
    · funext t
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.add_apply, s]
      module
    · rfl

/-- The inverse weight is square integrable. -/
private theorem integrable_weight {r : ℝ} (hr : 0 < r) :
    Integrable fun t => exp (-weightLog r t) ^ 2 := by
  have hc : Continuous (weightLog r) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).continuousAt
  have h : IsDecayingPath r fun t => exp (-weightLog r t) := ⟨exp (r * log 2), fun t => by
    rw [norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
    linarith [sub_le_weightLog hr.le t]⟩
  refine (h.integrable_norm hr (by fun_prop)).mono' (by fun_prop) (.of_forall fun t => ?_)
  rw [norm_pow, sq]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hr.le (log_nonneg (one_le_cosh t))

/-- **Equations with limits** which are onto on the bounded paths have square integrable
solutions. -/
theorem hasSquareSolutions_of_ends [CompleteSpace H] (hκ : 0 < κ)
    (hBp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hBm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hp : HasSquareSolutions i A fun _ => Bp) (hm : HasSquareSolutions i A fun _ => Bm)
    (h : rightHandSides i A B = ⊤) : HasSquareSolutions i A B := by
  obtain ⟨L, hL, herr⟩ := exists_error (i := i) (A := A) hκ hBp hBm
  obtain ⟨Kp, hKp, hp⟩ := hp
  obtain ⟨Km, hKm, hm⟩ := hm
  obtain ⟨δ, hδ, hδ'⟩ := exists_rightHandSides_eq_top_of_near h
  set r := min κ (δ / 2)
  have hr : 0 < r := lt_min hκ (half_pos hδ)
  have hwc : Continuous (weightLog r) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_weightLog r t).continuousAt
  have hw0 (t : ℝ) : 0 ≤ weightLog r t := mul_nonneg hr.le (log_nonneg (one_le_cosh t))
  have htc : Continuous tanh :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh t).continuousAt
  have hTn (t : ℝ) : ‖(r * tanh t) • ContinuousLinearMap.id ℝ H‖ ≤ r := by
    refine (norm_smul_le (r * tanh t) (ContinuousLinearMap.id ℝ H)).trans ?_
    rw [norm_mul, norm_of_nonneg hr.le, mul_assoc]
    exact mul_le_of_le_one_right hr.le (mul_le_one₀ (abs_tanh_lt_one t).le (norm_nonneg _)
      ContinuousLinearMap.norm_id_le)
  let T : ℝ →ᵇ (H →L[ℝ] H) := .ofNormedAddCommGroup _ (by fun_prop) r hTn
  have hTB : ‖B - T - B‖ ≤ r := (BoundedContinuousFunction.norm_le hr.le).2 fun t => by
    change ‖B t - T t - B t‖ ≤ r
    rw [sub_sub_cancel_left, norm_neg]
    exact hTn t
  obtain ⟨C₂, hC₂⟩ := exists_isWeak_norm_le
    (hδ' (B - T) (hTB.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))))
  set I := ∫ t, exp (-weightLog r t) ^ 2
  have hI : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
  set N := C₂ ^ 2 * L ^ 2 * (2 * (Kp + Km))
  have hN : 0 ≤ N := by positivity
  refine ⟨4 * Kp + 4 * Km + 2 * N * (1 + I), by positivity, fun f hf => ?_⟩
  obtain ⟨x, hx, hxi, hxt, hxm⟩ := hp f hf
  obtain ⟨y, hy, hyi, hyt, hym⟩ := hm f hf
  obtain ⟨u, s, hu, hu', hs⟩ := herr f x y hx hy
  set E := ∫ t, ‖f t‖ ^ 2
  have hE : 0 ≤ E := integral_nonneg fun t => sq_nonneg _
  -- the weighted error
  have hg (t : ℝ) : ‖exp (weightLog r t) • s t‖ ≤ L * √(2 * (Kp + Km) * E) := by
    have h1 : exp (weightLog r t) * exp (-κ * |t|) ≤ 1 := by
      rw [← exp_add, exp_le_one_iff]
      nlinarith [weightLog_le hr.le t, min_le_left κ (δ / 2), abs_nonneg t]
    have h2 : ‖x t‖ + ‖y t‖ ≤ √(2 * (Kp + Km) * E) :=
      le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖x t‖ - ‖y t‖), hxt t, hyt t])
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    calc _ ≤ exp (weightLog r t) * (L * exp (-κ * |t|) * (‖x t‖ + ‖y t‖)) :=
          mul_le_mul_of_nonneg_left (hs t) (exp_pos _).le
      _ = exp (weightLog r t) * exp (-κ * |t|) * (L * (‖x t‖ + ‖y t‖)) := by ring
      _ ≤ 1 * (L * √(2 * (Kp + Km) * E)) := by gcongr
      _ = _ := one_mul _
  let g : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => exp (weightLog r t) • s t) (by fun_prop) _ hg
  obtain ⟨w, hw, hwn⟩ := hC₂ g
  have hwN : ‖w‖ ^ 2 ≤ N * E := by
    have h1 : ‖g‖ ^ 2 ≤ (L * √(2 * (Kp + Km) * E)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((BoundedContinuousFunction.norm_le (by positivity)).2 hg) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
    rw [mul_pow, sq_sqrt (by positivity)] at h1
    rw [mul_pow] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 (sq_nonneg C₂)).trans_eq (by ring))
  have hz (t : ℝ) : ‖exp (-weightLog r t) • w t‖ ≤ exp (-weightLog r t) * ‖w‖ := by
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm t) (exp_pos _).le
  let z : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => exp (-weightLog r t) • w t) (by fun_prop) ‖w‖
    fun t => (hz t).trans (mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.2 (neg_nonpos.2 (hw0 t))))
  have hzw : IsWeak i A B s z := by
    refine IsWeak.of_expSmul (hasDerivAt_weightLog r) ?_
    have h1 : (fun t => exp (weightLog r t) • z t) = w := funext fun t => by
      change exp (weightLog r t) • exp (-weightLog r t) • w t = w t
      rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
    rw [h1]
    exact hw
  have hv (t : ℝ) : ‖(u - z) t‖ ^ 2 ≤
      4 * ‖x t‖ ^ 2 + 4 * ‖y t‖ ^ 2 + 2 * (N * E) * exp (-weightLog r t) ^ 2 := by
    have h1 : ‖(u - z) t‖ ≤ ‖x t‖ + ‖y t‖ + exp (-weightLog r t) * ‖w‖ :=
      (norm_sub_le (u t) (z t)).trans (add_le_add (hu' t) (hz t))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := mul_le_mul_of_nonneg_left hwN (sq_nonneg (exp (-weightLog r t)))
    nlinarith [sq_nonneg (‖x t‖ - ‖y t‖),
      sq_nonneg (‖x t‖ + ‖y t‖ - exp (-weightLog r t) * ‖w‖)]
  have hi : Integrable fun t => 4 * ‖x t‖ ^ 2 + 4 * ‖y t‖ ^ 2 :=
    (hxi.const_mul 4).add (hyi.const_mul 4)
  have hi' := (integrable_weight hr).const_mul (2 * (N * E))
  refine ⟨u - z, by simpa using hu.sub hzw,
    (hi.add hi').mono' (by fun_prop) (.of_forall fun t => ?_), fun t => ?_, ?_⟩
  · rw [norm_of_nonneg (sq_nonneg _)]
    exact hv t
  · have h1 : exp (-weightLog r t) ^ 2 ≤ 1 :=
      pow_le_one₀ (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (hw0 t)))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hN hE)
    have h3 := mul_nonneg (mul_nonneg hN hE) hI
    nlinarith [hv t, hxt t, hyt t]
  · refine (integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _) (hi.add hi')
      (.of_forall hv)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi hi', integral_add (hxi.const_mul 4) (hyi.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul]
    nlinarith [mul_nonneg hN hE]

end FarTopology.InstantonClosed.Cylinder
