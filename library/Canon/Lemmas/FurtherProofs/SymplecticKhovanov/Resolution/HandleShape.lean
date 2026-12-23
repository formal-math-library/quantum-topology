/-
The shape of a handle.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Handle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleRadius

/-!
# The shape of a handle

The plane of a handle is on the diagonal near zero and far from zero on one of two sides.  The
surface is embedded, and over the origin of the plane the matrices lie over an arc that is a graph.

## Main definitions

* `SymplecticKhovanov.spanSide`, `SymplecticKhovanov.spanSpread`: the plane.
* `SymplecticKhovanov.spanRise η N`: the height over the plane.
* `SymplecticKhovanov.spanHandle η F R B N`: the handle.

## Main results

* `SymplecticKhovanov.IsSpanPotential.isCross`: the shape.
* `SymplecticKhovanov.IsSpanRadius.exists_graph`: the arc is a graph.
* `SymplecticKhovanov.IsSpanRadius.injOn`: the surface is embedded.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- The function `N` is the integral of the smooth step. -/
structure IsStepIntegral (N : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ N
  hasDerivAt : ∀ x, HasDerivAt N (smoothTransition x) x
  eq_zero : ∀ x ≤ 0, N x = 0
  sub_one_le : ∀ x, x - 1 ≤ N x

/-- The integral of a smooth function is smooth. -/
theorem contDiff_integral_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..x, f t) ∧
      ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := fun x =>
    (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩, hd⟩
  rwa [funext fun x => (hd x).deriv]

/-- The integral of the smooth step from zero on. -/
theorem exists_isStepIntegral : ∃ N, IsStepIntegral N := by
  have hi : ∀ a b : ℝ, IntervalIntegrable smoothTransition MeasureTheory.volume a b := fun a b =>
    smoothTransition.continuous.intervalIntegrable a b
  have h0 : ∀ x ≤ 0, ∫ t in (0 : ℝ)..x, smoothTransition t = 0 := fun x hx => by
    refine intervalIntegral.integral_zero_ae (.of_forall fun t ht => ?_)
    rw [uIoc_of_ge hx] at ht
    exact smoothTransition.zero_of_nonpos ht.2
  obtain ⟨hN, hd⟩ := contDiff_integral_zero smoothTransition.contDiff
  refine ⟨_, hN, hd, h0, fun x => ?_⟩
  rcases le_total x 0 with h | h
  · rw [h0 x h]
    linarith
  have h1 : ∀ y, 0 ≤ y → 0 ≤ ∫ t in (0 : ℝ)..y, smoothTransition t := fun y hy =>
    intervalIntegral.integral_nonneg hy fun t _ => smoothTransition.nonneg t
  rcases le_total x 1 with h' | h'
  · linarith [h1 x h]
  · have h2 : ∫ t in (1 : ℝ)..x, smoothTransition t = x - 1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le h'] at ht
        exact smoothTransition.one_of_one_le ht.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 x), h2]
    linarith [h1 1 zero_le_one]

/-- The integral of the step is not negative. -/
theorem IsStepIntegral.nonneg {N : ℝ → ℝ} (hN : IsStepIntegral N) (x : ℝ) : 0 ≤ N x := by
  rcases le_total x 0 with h | h
  · exact (hN.eq_zero x h).ge
  · rw [← hN.eq_zero 0 le_rfl]
    exact monotone_of_deriv_nonneg (fun x => (hN.hasDerivAt x).differentiableAt)
      (fun x => (hN.hasDerivAt x).deriv ▸ smoothTransition.nonneg x) h

/-- The side on which the plane is. -/
def spanSide (t : ℝ) : ℝ := 2 / π * spanAngle t - 1

/-- The distance from the diagonal. -/
def spanSpread (s : ℝ) : ℝ := s * smoothTransition (s ^ 2 - 1)

/-- The height over the plane, for the integral `N` of the step. -/
def spanRise (η : ℝ) (N : ℝ → ℝ) (s : ℝ) : ℝ := N (s ^ 2 - 1) / (π * η ^ 4 / 128)

variable {η s t u : ℝ} {F A G R M : ℝ × ℝ → ℝ} {N : ℝ → ℝ}

/-- Where the height over the plane is not zero, the plane is not on the diagonal. -/
theorem IsStepIntegral.spanSpread_ne_zero (hN : IsStepIntegral N) (hs : spanRise η N s ≠ 0) :
    spanSpread s ≠ 0 := by
  have h1 : 0 < s ^ 2 - 1 := by
    by_contra! h1
    exact hs (by rw [spanRise, hN.eq_zero _ h1, zero_div])
  refine mul_ne_zero ?_ (smoothTransition.pos_of_pos h1).ne'
  rintro rfl
  norm_num at h1

/-- The derivative of the height over the plane. -/
theorem IsStepIntegral.hasDerivAt_spanRise (hN : IsStepIntegral N) (η s : ℝ) :
    HasDerivAt (spanRise η N) (2 * spanSpread s / (π * η ^ 4 / 128)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).sub_const 1
  refine ((HasDerivAt.comp s (hN.hasDerivAt _) h1).div_const _).congr_deriv ?_
  rw [spanSpread]
  ring

/-- The height on the sphere is smooth. -/
theorem IsSpanPotential.contDiff_spanCap (h : IsSpanPotential η F A) :
    ContDiff ℝ ∞ (spanCap η F) := by
  have hF := h.contDiff
  unfold spanCap
  fun_prop

/-- The derivative of the height on the sphere. -/
theorem IsSpanPotential.hasDerivAt_spanCap (h : IsSpanPotential η F A) (u : ℝ) :
    HasDerivAt (spanCap η F)
      (fderiv ℝ F (0, η / 2 * (1 + u)) (0, 1) * (η / 2) / (η ^ 4 / 64)) u := by
  have h1 : HasDerivAt (fun u => η / 2 * (1 + u)) (η / 2 * 1) u :=
    ((hasDerivAt_id u).const_add 1).const_mul (η / 2)
  rw [mul_one] at h1
  exact (HasDerivAt.comp (h₂ := fun r => F (0, r)) u
    (hasDerivAt_snd_of_contDiff h.contDiff 0 (η / 2 * (1 + u))) h1).div_const _

/-- The height vanishes at the lower end. -/
theorem IsSpanPotential.spanCap_neg_one (h : IsSpanPotential η F A) : spanCap η F (-1) = 0 := by
  obtain ⟨K, -, hFK, -, -⟩ := h.exists_mean
  rw [spanCap, add_neg_cancel, mul_zero, hFK, zero_mul, zero_div]

/-- The height is large at the upper end. -/
theorem IsSpanPotential.spanCap_one (h : IsSpanPotential η F A) (hη : 0 < η) (hη' : η ≤ 1) :
    96 ≤ spanCap η F 1 := by
  obtain ⟨K, -, hFK, hKm, -⟩ := h.exists_mean
  have e : η / 2 * (1 + 1) = η := by ring
  rw [spanCap, le_div_iff₀ (by positivity), hFK, e]
  have h1 := (hKm (0, η)).1
  have h2 : 0 < η ^ 3 := by positivity
  nlinarith

/-- **The shape of the handle.** -/
theorem IsSpanPotential.isCross (h : IsSpanPotential η F A) (hη : 0 < η) (hη' : η ≤ 1)
    (hN : IsStepIntegral N) : IsCross (spanCap η F) (spanRise η N) := by
  have hC : 0 < π * η ^ 4 / 128 := by positivity
  refine ⟨h.contDiff_spanCap, ?_, ?_, by linarith [h.spanCap_one hη hη'], fun u _ => ?_, ?_,
    fun s => by rw [spanRise, neg_sq, spanRise], fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have := hN.contDiff
    unfold spanRise
    fun_prop
  · exact h.spanCap_neg_one
  · rw [(h.hasDerivAt_spanCap u).deriv]
    have := h.deriv_pos (0, η / 2 * (1 + u))
    positivity
  · rw [spanRise, hN.eq_zero _ (by norm_num), zero_div]
  · rw [(hN.hasDerivAt_spanRise η s).deriv]
    have := mul_nonneg hs (smoothTransition.nonneg (s ^ 2 - 1))
    exact div_nonneg (mul_nonneg zero_le_two this) hC.le
  · rw [(hN.hasDerivAt_spanRise η s).deriv]
    exact div_ne_zero (mul_ne_zero two_ne_zero (hN.spanSpread_ne_zero hs)) hC.ne'
  · refine Tendsto.atTop_div_const hC (tendsto_atTop_mono (fun s => hN.sub_one_le (s ^ 2 - 1)) ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      (tendsto_pow_atTop two_ne_zero))

/-- The derivative in a direction, by the partial derivatives. -/
theorem fderiv_apply_prod (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ F p (a, b) = a * fderiv ℝ F p (1, 0) + b * fderiv ℝ F p (0, 1) := by
  have h2 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
  rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The area increases with the radius. -/
theorem IsSpanPotential.strictMono (h : IsSpanPotential η F A) (φ : ℝ) :
    StrictMono fun r => F (φ, r) :=
  strictMono_of_deriv_pos fun r =>
    (hasDerivAt_snd_of_contDiff h.contDiff φ r).deriv ▸ h.deriv_pos _

/-- **The time on the arc.**  Over the origin of the plane the radius `ρ` depends on the time, and
the real part determines the time. -/
theorem IsSpanPotential.exists_time (h : IsSpanPotential η F A) (hη : 0 < η) {G : ℝ × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hFG : ∀ φ x, F (φ, G (φ, x)) = x) :
    ∃ ρ T : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < ρ t) ∧
      (∀ t, F (spanAngle t, ρ t) = η ^ 4 / 64 * (t ^ 2 + 1)) ∧ ContDiff ℝ ∞ T ∧
      (StrictAnti fun t => ρ t * cos (spanAngle t)) ∧
      (∀ x, ρ (T x) * cos (spanAngle (T x)) = x) ∧ ∀ t, T (ρ t * cos (spanAngle t)) = t := by
  obtain ⟨K, -, hFK, hKm, -⟩ := h.exists_mean
  have ha := contDiff_spanAngle
  set ρ : ℝ → ℝ := fun t => G (spanAngle t, η ^ 4 / 64 * (t ^ 2 + 1)) with hρ
  have hρs : ContDiff ℝ ∞ ρ := by fun_prop
  have hρF : ∀ t, F (spanAngle t, ρ t) = η ^ 4 / 64 * (t ^ 2 + 1) := fun t => hFG _ _
  have hρ0 : ∀ t, η ^ 2 / 160 * (t ^ 2 + 1) ≤ ρ t := fun t => by
    have h1 := hρF t
    have h2 := hKm (spanAngle t, ρ t)
    have h3 : 0 < η ^ 4 / 64 * (t ^ 2 + 1) := by positivity
    rw [hFK] at h1
    dsimp only at h1
    have h4 : 0 < K (spanAngle t, ρ t) := (by positivity : 0 < 3 / 2 * η ^ 2).trans_le h2.1
    have h5 : 0 < ρ t := by
      by_contra! h5
      linarith [mul_nonpos_of_nonpos_of_nonneg h5 h4.le]
    have h6 : η ^ 4 / 64 * (t ^ 2 + 1) ≤ ρ t * (5 / 2 * η ^ 2) :=
      h1.symm.trans_le (mul_le_mul_of_nonneg_left h2.2 h5.le)
    have h7 : 0 < η ^ 2 := by positivity
    by_contra! h8
    nlinarith
  have hρp : ∀ t, 0 < ρ t := fun t =>
    (by positivity : 0 < η ^ 2 / 160 * (t ^ 2 + 1)).trans_le (hρ0 t)
  have hρs' : ∀ t, |t| ≤ 1 → ρ t ≤ η ^ 2 / 32 := fun t ht => by
    have h1 := hρF t
    have h2 := mul_le_mul_of_nonneg_left (hKm (spanAngle t, ρ t)).1 (hρp t).le
    rw [hFK] at h1
    have h3 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
    have h4 : 0 < η ^ 2 := by positivity
    have h6 : η ^ 4 / 64 * (t ^ 2 + 1) ≤ η ^ 4 / 32 := by nlinarith [pow_pos hη 4]
    have h7 := h2.trans (h1.trans_le h6)
    by_contra! h5
    nlinarith
  -- the derivative
  have hd : ∀ t, HasDerivAt (fun t => -(ρ t * cos (spanAngle t)))
      (-(deriv ρ t * cos (spanAngle t) + ρ t * (-sin (spanAngle t) * deriv spanAngle t))) t :=
    fun t => ((hρs.differentiable (by simp) t).hasDerivAt.mul (hasDerivAt_spanAngle t).cos).neg
  have hdp : ∀ t, 0 < deriv (fun t => -(ρ t * cos (spanAngle t))) t := fun t => by
    have h1 : HasDerivAt (fun t => F (spanAngle t, ρ t))
        (fderiv ℝ F (spanAngle t, ρ t) (deriv spanAngle t, deriv ρ t)) t :=
      HasFDerivAt.comp_hasDerivAt_of_eq t (h.contDiff.differentiable (by simp) _).hasFDerivAt
        ((hasDerivAt_spanAngle t).prodMk (hρs.differentiable (by simp) t).hasDerivAt) rfl
    have h2 : HasDerivAt (fun t : ℝ => η ^ 4 / 64 * (t ^ 2 + 1)) (η ^ 4 / 64 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).add_const 1).const_mul (η ^ 4 / 64)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall hρF))
    rw [fderiv_apply_prod] at h3
    have h4 := h.deriv_pos (spanAngle t, ρ t)
    rw [(hd t).deriv]
    refine pos_of_mul_pos_right ?_ h4.le
    have h5 : 0 ≤ deriv spanAngle t := monotone_spanAngle.deriv_nonneg
    have h6 : 0 ≤ sin (spanAngle t) := sin_nonneg_of_mem_Icc (spanAngle_mem t)
    have h7 : 0 ≤ deriv spanAngle t *
        (cos (spanAngle t) * fderiv ℝ F (spanAngle t, ρ t) (1, 0)) := by
      rcases le_total 1 |t| with h7 | h7
      · rw [deriv_spanAngle_eq_zero h7, zero_mul]
      · exact mul_nonneg h5 (h.cos_mul_nonneg _ h6 _ ⟨(hρp t).le, hρs' t h7⟩)
    have h8 : fderiv ℝ F (spanAngle t, ρ t) (0, 1) *
        -(deriv ρ t * cos (spanAngle t) + ρ t * (-sin (spanAngle t) * deriv spanAngle t)) =
      η ^ 4 / 32 * -(t * cos (spanAngle t)) + deriv spanAngle t *
        (cos (spanAngle t) * fderiv ℝ F (spanAngle t, ρ t) (1, 0)) +
          fderiv ℝ F (spanAngle t, ρ t) (0, 1) * ρ t * sin (spanAngle t) * deriv spanAngle t := by
      linear_combination -cos (spanAngle t) * h3
    have h9 := hρp t
    rw [h8]
    rcases eq_or_ne t 0 with rfl | ht
    · have h10 := deriv_spanAngle_zero_pos
      rw [zero_mul, neg_zero, mul_zero, zero_add]
      refine add_pos_of_nonneg_of_pos h7 ?_
      rw [spanAngle_zero, sin_pi_div_two, mul_one]
      rw [spanAngle_zero] at h4
      positivity
    · have h10 : 0 < -(t * cos (spanAngle t)) := by
        rcases ht.lt_or_gt with ht | ht
        · exact neg_pos.2 (mul_neg_of_neg_of_pos ht (cos_spanAngle_pos ht))
        · exact neg_pos.2 (mul_neg_of_pos_of_neg ht (cos_spanAngle_neg ht))
      positivity
  have hc : 0 < η ^ 2 / 160 := by positivity
  have hs : Function.Surjective fun t => -(ρ t * cos (spanAngle t)) := by
    refine (show Continuous _ from (hρs.mul (contDiff_cos.comp ha)).neg.continuous).surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
      filter_upwards [eventually_ge_atTop 1] with t ht
      refine le_trans ?_ (hρ0 t) |>.trans_eq (by simp [spanAngle_of_one_le ht])
      exact mul_le_mul_of_nonneg_left (by rw [id]; nlinarith) hc.le
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc)
      filter_upwards [eventually_le_atBot (-1)] with t ht
      refine le_trans (b := -ρ t) (by simp [spanAngle_of_le ht]) ?_
      rw [neg_le, ← mul_neg]
      exact (mul_le_mul_of_nonneg_left (by rw [id]; nlinarith) hc.le).trans (hρ0 t)
  obtain ⟨T, hT, h1, h2⟩ := exists_contDiff_fibrewise_inverse (P := ℝ)
    (f := fun p => -(ρ p.2 * cos (spanAngle p.2))) (by fun_prop) (fun _ => hdp) fun _ => hs
  exact ⟨ρ, fun x => T (0, -x), hρs, hρp, hρF, by fun_prop,
    fun x y hxy => neg_lt_neg_iff.1 (strictMono_of_deriv_pos hdp hxy),
    fun x => neg_injective (h2 0 (-x)), h1 0⟩

/-- On the handle the radius is at most `η`. -/
theorem IsSpanRadius.mem_Icc (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A) (hη : 0 < η)
    (hη' : η ≤ 1) (hu : u ∈ Icc (-1) 1) (ht : spanCap η F u ≤ t ^ 2 + 1) : R (u, t) ∈ Icc 0 η := by
  rcases le_total 1 |t| with h1 | h1
  · rw [hR.eq_mul, hR.eq_of_le u t h1]
    exact ⟨mul_nonneg (by linarith [hu.1]) (by positivity), by nlinarith [hu.2]⟩
  · have h2 := (hR.small h hη hη' hu.1 h1 ht).1
    exact ⟨h2.1, h2.2.trans (by nlinarith)⟩

/-- **The arc over the origin of the plane is a graph.** -/
theorem IsSpanRadius.exists_graph (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A)
    (hη : 0 < η) (hη' : η ≤ 1) {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hFG : ∀ φ x, F (φ, G (φ, x)) = x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ 0 < f 0 ∧
      (∃ ρ < η, ∀ x, ρ ≤ |x| → f x = 0) ∧ {x | ∃ u ∈ Icc (-1 : ℝ) 1, ∃ t,
        t ^ 2 + 1 = spanCap η F u ∧ x = -spanEntry R (u, t)} = graphArc f (-η) η := by
  obtain ⟨ρ, T, hρ, hρ0, hρF, hT, hanti, h1, h2⟩ := h.exists_time hη hG hFG
  obtain ⟨K, -, hFK, -, hKπ⟩ := h.exists_mean
  have ha := contDiff_spanAngle
  have hsin : ∀ t, 0 ≤ sin (spanAngle t) := fun t => sin_nonneg_of_mem_Icc (spanAngle_mem t)
  have hF0 : ∀ t, 1 ≤ |t| → ∀ r, F (spanAngle t, r) = F (0, r) := fun t ht r => by
    rcases le_abs.1 ht with h3 | h3
    · rw [spanAngle_of_one_le h3, hFK, hFK, hKπ]
    · rw [spanAngle_of_le (by linarith)]
  have hcap : ∀ u, F (0, η / 2 * (1 + u)) = η ^ 4 / 64 * spanCap η F u := fun u => by
    rw [spanCap, mul_div_cancel₀ _ (by positivity)]
  have hRρ : ∀ u t, t ^ 2 + 1 = spanCap η F u → R (u, t) = ρ t := fun u t ht =>
    (h.strictMono (spanAngle t)).injective (by rw [hR.area, hρF, hcap, ht])
  have hpt : ∀ u t, t ^ 2 + 1 = spanCap η F u → -spanEntry R (u, t) =
      (⟨ρ t * cos (spanAngle t), ρ t * sin (spanAngle t)⟩ : ℂ) := fun u t ht => by
    rw [spanEntry, neg_neg, hRρ u t ht, spanTurn, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : η / 2 * (1 + 1) = η := by ring
  refine ⟨fun x => ρ (T x) * sin (spanAngle (T x)), by fun_prop,
    fun x => mul_nonneg (hρ0 _).le (hsin _), ?_, ⟨ρ 1, ?_, fun x hx => ?_⟩, ?_⟩
  · have h3 := h2 0
    rw [spanAngle_zero, cos_pi_div_two, mul_zero] at h3
    beta_reduce
    rw [h3, spanAngle_zero, sin_pi_div_two, mul_one]
    exact hρ0 0
  · refine (h.strictMono 0).lt_iff_lt.1 ?_
    rw [← hF0 1 (by simp), hρF]
    nth_rw 2 [← e]
    rw [hcap]
    exact mul_lt_mul_of_pos_left (by linarith [h.spanCap_one hη hη']) (by positivity)
  · have h4 : ρ (-1) = ρ 1 := (h.strictMono 0).injective (by
      rw [← hF0 (-1) (by simp), ← hF0 1 (by simp), hρF, hρF, neg_sq])
    beta_reduce
    rcases le_abs.1 hx with h3 | h3
    · have h5 : T x ≤ -1 := hanti.le_iff_ge.1 (by
        rw [h1, spanAngle_of_le le_rfl, cos_zero, mul_one, h4]
        exact h3)
      rw [spanAngle_of_le h5, sin_zero, mul_zero]
    · have h5 : 1 ≤ T x := hanti.le_iff_ge.1 (by
        rw [h1, spanAngle_of_one_le le_rfl, cos_pi]
        linarith)
      rw [spanAngle_of_one_le h5, sin_pi, mul_zero]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, t, ht, rfl⟩
      rw [hpt u t ht]
      refine ⟨ρ t * cos (spanAngle t), abs_le.1 ?_, by simp only [h2]⟩
      have h3 := (hR.mem_Icc h hη hη' hu ht.ge).2
      rw [hRρ u t ht] at h3
      rw [abs_mul, abs_of_pos (hρ0 t)]
      exact (mul_le_of_le_one_right (hρ0 t).le (abs_cos_le_one _)).trans h3
    · rintro _ ⟨x, hx, rfl⟩
      have h3 : T x ^ 2 + 1 ≤ spanCap η F 1 := by
        rcases le_total 1 |T x| with h4 | h4
        · have h5 : |cos (spanAngle (T x))| = 1 := by
            rcases le_abs.1 h4 with h5 | h5
            · simp [spanAngle_of_one_le h5]
            · simp [spanAngle_of_le (show T x ≤ -1 by linarith)]
          have h6 : ρ (T x) ≤ η := by
            have h7 := abs_le.2 hx
            rwa [← h1 x, abs_mul, h5, mul_one, abs_of_pos (hρ0 _)] at h7
          have h7 := (h.strictMono 0).monotone h6
          beta_reduce at h7
          rw [← hF0 _ h4, hρF] at h7
          nth_rw 2 [← e] at h7
          rw [hcap] at h7
          exact le_of_mul_le_mul_left h7 (by positivity)
        · linarith [h.spanCap_one hη hη', (sq_le_one_iff_abs_le_one _).2 h4]
      have h4 : spanCap η F (-1) ≤ T x ^ 2 + 1 := by
        rw [h.spanCap_neg_one]
        positivity
      obtain ⟨u, hu, hut⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        h.contDiff_spanCap.continuous.continuousOn ⟨h4, h3⟩
      exact ⟨u, hu, T x, hut.symm, by rw [hpt u (T x) hut.symm, h1]⟩

/-- The handle with the radius `R` and the factor `B` of the mixed blocks. -/
def spanHandle (η : ℝ) (F R : ℝ × ℝ → ℝ) (B : ℝ × ℝ → ℂ) (N : ℝ → ℝ) : Handle where
  entry := spanEntry R
  block := B
  side := spanSide
  spread := spanSpread
  cap := spanCap η F
  rise := spanRise η N

/-- The angle and the square determine the time. -/
theorem eq_of_spanAngle_eq {t' : ℝ} (h : spanAngle t = spanAngle t') (h' : t ^ 2 = t' ^ 2) :
    t = t' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | rfl
  · exact h1
  · rcases lt_trichotomy t' 0 with h2 | rfl | h2
    · have h3 := cos_spanAngle_neg (neg_pos.2 h2)
      rw [h] at h3
      exact absurd (cos_spanAngle_pos h2) h3.not_gt
    · exact neg_zero
    · have h3 := cos_spanAngle_pos (neg_neg_iff_pos.2 h2)
      rw [h] at h3
      exact absurd (cos_spanAngle_neg h2) h3.not_gt

/-- The side determines the angle. -/
theorem spanSide_eq_iff {t' : ℝ} : spanSide t = spanSide t' ↔ spanAngle t = spanAngle t' := by
  rw [spanSide, spanSide, sub_left_inj, mul_right_inj' (by positivity)]

/-- The plane determines its coordinates. -/
theorem Handle.plane_eq_iff {H : Handle} {s t s' t' : ℝ} : H.plane s t = H.plane s' t' ↔
    s = s' ∧ H.side t * H.spread s = H.side t' * H.spread s' := by
  have h1 : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [Handle.plane, Handle.plane, mul_right_inj' h1, Complex.ext_iff]
  simp

/-- The radius vanishes only at the lower end. -/
theorem IsSpanRadius.eq_neg_one (hR : IsSpanRadius η F R M) (hη : 0 < η) (h : R (u, t) = 0) :
    u = -1 := by
  rw [hR.eq_mul] at h
  have h1 := ((by positivity : 0 < 3 / 10 * η).trans_le (hR.mem (u, t)).1).ne'
  linarith [(mul_eq_zero.1 h).resolve_right h1]

/-- **The surface is embedded.** -/
theorem IsSpanRadius.injOn (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A) (hη : 0 < η)
    (hN : IsStepIntegral N) (B : ℝ × ℝ → ℂ) : InjOn (fun x : ℝ × ℝ × ℝ =>
      (spanEntry R (x.1, x.2.2), (spanHandle η F R B N).plane x.2.1 x.2.2))
        (spanHandle η F R B N).surface := by
  rintro ⟨u, s, t⟩ ⟨hu, hs⟩ ⟨u', s', t'⟩ ⟨hu', hs'⟩ he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  obtain ⟨rfl, h3⟩ := Handle.plane_eq_iff.1 h2
  have h0 : ∀ {u t}, u ∈ Icc (-1 : ℝ) 1 → 0 ≤ R (u, t) := fun {u t} hu => by
    rw [hR.eq_mul]
    exact mul_nonneg (by linarith [hu.1]) ((by positivity : 0 ≤ 3 / 10 * η).trans (hR.mem _).1)
  have h4 : R (u, t) = R (u', t') := by
    have h5 := congrArg norm h1
    simpa [spanEntry, norm_spanTurn, abs_of_nonneg (h0 hu), abs_of_nonneg (h0 hu')] using h5
  change t ^ 2 + 1 = spanCap η F u + spanRise η N s at hs
  change t' ^ 2 + 1 = spanCap η F u' + spanRise η N s at hs'
  have h6 : spanAngle t = spanAngle t' ∧ u = u' := by
    by_cases h6 : R (u, t) = 0
    · obtain rfl := hR.eq_neg_one hη h6
      obtain rfl := hR.eq_neg_one hη (h4 ▸ h6)
      refine ⟨spanSide_eq_iff.1 (mul_right_cancel₀ ?_ h3), rfl⟩
      have h7 : spanRise η N s ≠ 0 := fun h7 => by
        rw [h7, h.spanCap_neg_one] at hs
        linarith [sq_nonneg t]
      exact hN.spanSpread_ne_zero h7
    · have h7 : spanTurn t = spanTurn t' := by
        have h8 := neg_injective h1
        dsimp only at h8
        rw [← h4] at h8
        exact mul_left_cancel₀ (by simpa using h6) h8
      have h8 : cos (spanAngle t) = cos (spanAngle t') := by
        simpa [spanTurn, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h7
      have h9 := injOn_cos (spanAngle_mem t) (spanAngle_mem t') h8
      have h10 := hR.area u t
      rw [h9, h4, hR.area u' t'] at h10
      have h11 := (h.strictMono 0).injective h10
      refine ⟨h9, ?_⟩
      have := mul_left_cancel₀ (by positivity) h11
      linarith
  obtain ⟨h7, rfl⟩ := h6
  rw [eq_of_spanAngle_eq h7 (by linarith)]

end SymplecticKhovanov
