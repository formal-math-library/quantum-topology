/-
The energy of monopole trajectories does not concentrate in short times.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid

/-!
# Energy does not concentrate in time

A piece of trajectory between two slices of small speed loses little energy when it is short: the
functional changes at most by the gradients at its ends times its length in the space of pairs.
Around each time there are such slices at all scales, so energy cannot concentrate there.

## Main results

* `FurtherProofs.MonopoleKnot.exists_integral_le_of_forall_le`: the argument for functions of the
  time.
* `FurtherProofs.MonopoleKnot.exists_integral_sliceEnergy_le`: the energy of trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A continuous function takes a value at most its mean. -/
theorem exists_mul_le_integral {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : a ≤ b) :
    ∃ t ∈ Icc a b, f t * (b - a) ≤ ∫ τ in a..b, f τ := by
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h) hf.continuousOn
  refine ⟨t, ht, ?_⟩
  have h1 := intervalIntegral.integral_mono_on (μ := volume) h intervalIntegrable_const
    (hf.intervalIntegrable a b) fun τ hτ => hm hτ
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1

/-- **Energy does not concentrate** if the energy of an interval is bounded by the speeds at its
ends and the root of its length. -/
theorem exists_integral_le_of_forall_le {A E ε r : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ > 0, δ ≤ r ∧ ∀ (f : ℝ → ℝ) (t₀ : ℝ), Continuous f → (∀ t, 0 ≤ f t) →
      (∀ s t, t₀ - r ≤ s → s ≤ t → t ≤ t₀ + r →
        ∫ τ in s..t, f τ ≤ A * (1 + √(f s) + √(f t)) * √(t - s)) →
      ∫ τ in (t₀ - r)..(t₀ + r), f τ ≤ E → ∫ τ in (t₀ - δ)..(t₀ + δ), f τ ≤ ε := by
  -- a small window
  obtain ⟨ρ, hρ, hρr, hρA⟩ : ∃ ρ > 0, ρ ≤ r ∧ A * √(2 * ρ) ≤ ε / 2 := by
    refine ⟨min r ((ε / (2 * (A + 1))) ^ 2 / 2), by positivity, min_le_left _ _, ?_⟩
    have h1 : √(2 * min r ((ε / (2 * (A + 1))) ^ 2 / 2)) ≤ ε / (2 * (A + 1)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by linarith [min_le_right r ((ε / (2 * (A + 1))) ^ 2 / 2)]⟩
    refine (mul_le_mul_of_nonneg_left h1 hA).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  -- the energy in each annulus
  set κ := (ε / (8 * (A + 1))) ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (E / κ)
  refine ⟨ρ / 2 ^ k, by positivity, (div_le_self hρ.le (one_le_pow₀ one_le_two)).trans hρr,
    fun f t₀ hf hf0 hb hE => ?_⟩
  by_contra! hc
  set g := fun r => ∫ τ in (t₀ - r)..(t₀ + r), f τ with hg
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → g a ≤ g b := fun {a b} ha hab =>
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ hf0) (hf.intervalIntegrable _ _)
  have hstep : ∀ a : ℝ, 0 < a → a ≤ ρ → ε < g (a / 2) → g (a / 2) + κ ≤ g a := by
    intro a ha haρ hgε
    have hi := fun a b => hf.intervalIntegrable (μ := volume) a b
    set D := g a - g (a / 2) with hD
    have e1 : D = (∫ τ in (t₀ - a)..(t₀ - a / 2), f τ) + ∫ τ in (t₀ + a / 2)..(t₀ + a), f τ := by
      rw [hD, hg]
      beta_reduce
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - a) (t₀ - a / 2)) (hi _ _),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (t₀ - a / 2) (t₀ + a / 2)) (hi _ _)]
      ring
    have e2 : 0 ≤ ∫ τ in (t₀ - a)..(t₀ - a / 2), f τ :=
      intervalIntegral.integral_nonneg (by linarith) fun τ _ => hf0 τ
    have e3 : 0 ≤ ∫ τ in (t₀ + a / 2)..(t₀ + a), f τ :=
      intervalIntegral.integral_nonneg (by linarith) fun τ _ => hf0 τ
    obtain ⟨s, hs, hs'⟩ := exists_mul_le_integral hf (show t₀ - a ≤ t₀ - a / 2 by linarith)
    obtain ⟨t, ht, ht'⟩ := exists_mul_le_integral hf (show t₀ + a / 2 ≤ t₀ + a by linarith)
    have h1 : g (a / 2) ≤ ∫ τ in s..t, f τ :=
      intervalIntegral.integral_mono_interval hs.2 (by linarith) ht.1 (ae_of_all _ hf0) (hi _ _)
    have h2 := hb s t (by linarith [hs.1]) (by linarith [hs.2, ht.1]) (by linarith [ht.2])
    have h3 : √(t - s) ≤ √(2 * a) := Real.sqrt_le_sqrt (by linarith [hs.1, ht.2])
    have h4 : ∀ σ, f σ * (a / 2) ≤ D → √(f σ) * √(2 * a) ≤ 2 * √D := fun σ h => by
      rw [← Real.sqrt_mul (hf0 σ), show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le],
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [show √4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
      linarith
    have h5 := h4 s (by linarith)
    have h6 := h4 t (by linarith)
    have h7 : √(2 * a) ≤ √(2 * ρ) := Real.sqrt_le_sqrt (by linarith)
    have h8 : (1 + √(f s) + √(f t)) * √(t - s) ≤ √(2 * ρ) + 4 * √D := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      linarith
    have h9 : A * (1 + √(f s) + √(f t)) * √(t - s) ≤ ε / 2 + 4 * A * √D := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left h8 hA).trans ?_
      linarith
    have h10 : ε / (8 * (A + 1)) ≤ √D := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg D]
    have h11 : κ ≤ D := (pow_le_pow_left₀ (by positivity) h10 2).trans_eq
      (Real.sq_sqrt (by linarith))
    linarith
  have hind : ∀ i ≤ k, g (ρ / 2 ^ i) + i * κ ≤ g ρ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep (ρ / 2 ^ i) (by positivity) (div_le_self hρ.le (one_le_pow₀ one_le_two)) (by
        rw [div_div, ← pow_succ]
        exact hc.trans_le (hmono (by positivity) (by gcongr; norm_num)))
      rw [div_div, ← pow_succ] at h2
      push_cast
      linarith
  have h1 := hind k le_rfl
  have h2 : g ρ ≤ E := (hmono hρ.le hρr).trans hE
  rw [div_lt_iff₀ hκ0] at hk
  have h3 : ε < g (ρ / 2 ^ k) := hc
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

include he

omit [T2Space Y] in
/-- The norm in terms of the scalar product. -/
theorem fieldNorm_zero_sq_le_fieldInner {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    fieldNorm e 0 x ^ 2 ≤ 4 * fieldInner e x x := by
  rw [fieldNorm_zero_sq, fieldInner, ← integral_const_mul]
  refine integral_mono (integrable_frameVolume he ((hx.2.continuous.norm.pow 2).add
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2)))
      ((integrable_frameVolume he (continuous_fieldInner hx hx)).const_mul 4) fun y => ?_
  have h1 : ∑ k, x.1 y k * x.1 y k = ∑ i, x.1 y i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [real_inner_self_eq_norm_sq, h1]
  linarith [sq_nonneg ‖x.2 y‖]

omit [T2Space Y] in
/-- The derivative of the scalar product of a path with a field. -/
theorem hasDerivAt_fieldInner_left {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) (t : ℝ) :
    HasDerivAt (fun s => fieldInner e (z s) h) (fieldInner e (timeDeriv 1 z t) h) t := by
  refine (hasDerivAt_integral he (contMDiff_fieldInner hz (isSmoothFamily_const hh)) t).congr_deriv
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  obtain ⟨h1, h2⟩ := hasDerivAt_timeDeriv hz t y
  have h3 := (h2.inner ℝ (hasDerivAt_const t (h.2 y))).add ((HasDerivAt.fun_sum
    fun j (_ : j ∈ Finset.univ) => (hasDerivAt_pi.1 h1 j).mul_const (h.1 y j)).const_mul (1 / 4))
  refine h3.deriv.trans ?_
  simp

omit [T2Space Y] in
/-- The distance of two slices of a path is bounded by its speed. -/
theorem fieldNorm_sub_le_integral {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {s t : ℝ}
    (hst : s ≤ t) :
    fieldNorm e 0 (z t - z s) ≤ 4 * ∫ τ in s..t, fieldNorm e 0 (timeDeriv 1 z τ) := by
  set h := z t - z s
  have hh : IsSmoothField h := ⟨(isSmoothField_slice hz t).1.sub (isSmoothField_slice hz s).1,
    (isSmoothField_slice hz t).2.sub (isSmoothField_slice hz s).2⟩
  have hc : Continuous fun τ => fieldNorm e 0 (timeDeriv 1 z τ) :=
    continuous_fieldNorm_family he (isSmoothFamily_timeDeriv hz 1) 0
  set F := fun τ => fieldNorm e 0 h * (∫ σ in s..τ, fieldNorm e 0 (timeDeriv 1 z σ)) -
    fieldInner e (z τ) h
  have hF : ∀ τ, HasDerivAt F (fieldNorm e 0 h * fieldNorm e 0 (timeDeriv 1 z τ) -
      fieldInner e (timeDeriv 1 z τ) h) τ := fun τ =>
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _).sub
        (hasDerivAt_fieldInner_left he hz hh τ)
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun τ => (hF τ).differentiableAt) fun τ => by
    rw [(hF τ).deriv]
    have h1 := (abs_le.1 (abs_fieldInner_le he (isSmoothField_slice
      (isSmoothFamily_timeDeriv hz 1) τ) hh)).2
    linarith
  have h1 := hmono hst
  simp only [F, intervalIntegral.integral_same, mul_zero, zero_sub] at h1
  have h2 := fieldNorm_zero_sq_le_fieldInner he hh
  have h3 : fieldInner e h h = fieldInner e (z t) h - fieldInner e (z s) h :=
    fieldInner_sub_left he (isSmoothField_slice hz t) (isSmoothField_slice hz s) hh
  have h4 : 0 ≤ fieldNorm e 0 h := Real.sqrt_nonneg _
  rcases h4.eq_or_lt with h5 | h5
  · rw [← h5]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hst fun τ _ =>
      Real.sqrt_nonneg _)
  · refine le_of_mul_le_mul_left ?_ h5
    linarith

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- A perturbation of linear growth is small against the gradient. -/
private theorem exists_perturbation_le (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : MonopoleFloer.Field Y, IsSmoothField x → IsSmoothField v →
      fieldNorm e 0 v ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) →
      fieldNorm e 0 v ^ 2 ≤ C * (1 + fieldNorm e 0 (gradient he u (fun _ => v) x)) := by
  obtain ⟨C, hC0, hC⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 B
  have := isFiniteMeasure_frameVolume he
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨2 * B ^ 2 * (√(V * C) + 1), by positivity, fun x v hx hv hB => ?_⟩
  have h1 := (integral_norm_pow_four_le he (contMDiff_direction he u hu hu0) hx).trans
    (hC x v hx hv hB)
  have hG : 0 ≤ fieldNorm e 0 (gradient he u (fun _ => v) x) := Real.sqrt_nonneg _
  generalize fieldNorm e 0 (gradient he u (fun _ => v) x) = G at *
  have hv0 : 0 ≤ fieldNorm e 0 v := Real.sqrt_nonneg _
  generalize fieldNorm e 0 v = b at *
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have h2 : N ≤ √(V * C) * (1 + G) := by
    have h3 := integral_mul_le_sqrt_mul_sqrt (μ := frameVolume e) (f := fun y => ‖x.2 y‖ ^ 2)
      (g := fun _ => 1) ((hx.2.continuous.norm.pow 2).memLp_of_hasCompactSupport
        (.of_compactSpace _)) (memLp_const 1)
    simp only [mul_one, one_pow, integral_const, smul_eq_mul, ← pow_mul] at h3
    have h4 : ∫ y, ‖x.2 y‖ ^ 4 ∂frameVolume e ≤ C * (1 + G) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
    refine h3.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h4)
      (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul hC0, Real.sqrt_sq (by positivity), Real.sqrt_mul hV]
    ring
  have h3 : (√N + 1) ^ 2 ≤ 2 * (N + 1) := by nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
  have h4 := pow_le_pow_left₀ hv0 hB 2
  rw [mul_pow] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg B)
  have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg B)
  have h7 := mul_nonneg (sq_nonneg B) hG
  linarith

/-- The functional decreases along trajectories up to a constant. -/
theorem exists_sq_le_fieldInner (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : MonopoleFloer.Field Y, IsSmoothField x → IsSmoothField v →
      fieldNorm e 0 v ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) →
      fieldNorm e 0 (gradient he u (fun _ => v) x) ^ 2 ≤ 16 * fieldInner e
          (gradient he u (fun _ => 0) x) (gradient he u (fun _ => v) x) + C ∧
        fieldNorm e 0 (gradient he u (fun _ => 0) x) ≤
          C * (1 + fieldNorm e 0 (gradient he u (fun _ => v) x)) := by
  obtain ⟨K, hK0, hK⟩ := exists_perturbation_le he hu hu0 B
  have hdir := contMDiff_direction he u hu hu0
  refine ⟨32 * K + 256 * K ^ 2 + 2, by positivity, fun x v hx hv hB => ?_⟩
  have h1 := hK x v hx hv hB
  have h2 := gradient_eq_add he u (fun _ => v) x
  set g := gradient he u (fun _ => v) x
  set g₀ := gradient he u (fun _ => 0) x
  have hg₀ : IsSmoothField g₀ := isSmoothField_gradient he hdir hx
  have hg : IsSmoothField g := h2 ▸ ⟨hg₀.1.add hv.1, hg₀.2.add hv.2⟩
  have h3 : fieldInner e g₀ g = fieldInner e g g - fieldInner e v g := by
    rw [← fieldInner_sub_left he hg hv hg, h2, add_sub_cancel_right]
  have h4 := fieldNorm_zero_sq_le_fieldInner he hg
  have h5 := (abs_le.1 (abs_fieldInner_le he hv hg)).2
  have h6 := fieldNorm_zero_sq_le he hg₀ hg
  have h7 : fieldNorm e 0 (g₀ - g) = fieldNorm e 0 v := by
    rw [h2, sub_add_cancel_left]
    simp [fieldNorm, derivNormSq]
  rw [h7] at h6
  have hG : 0 ≤ fieldNorm e 0 g := Real.sqrt_nonneg _
  have hG₀ : 0 ≤ fieldNorm e 0 g₀ := Real.sqrt_nonneg _
  have hb : 0 ≤ fieldNorm e 0 v := Real.sqrt_nonneg _
  rw [h3]
  generalize fieldNorm e 0 g = G at *
  generalize fieldNorm e 0 g₀ = G₀ at *
  generalize fieldNorm e 0 v = b at *
  constructor
  · have h8 : b * G ≤ G ^ 2 / 8 + 2 * b ^ 2 := by nlinarith [sq_nonneg (G - 4 * b)]
    have h9 : 2 * K * G ≤ G ^ 2 / 16 + 16 * K ^ 2 := by nlinarith [sq_nonneg (G - 16 * K)]
    linarith
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [mul_nonneg hK0 hG, sq_nonneg K, mul_nonneg (sq_nonneg K) hG, sq_nonneg (K * G),
      mul_nonneg (pow_nonneg hK0 3) hG, mul_nonneg hK0 (sq_nonneg G), pow_nonneg hK0 3,
      pow_nonneg hK0 4]

/-- **The energy of monopole trajectories does not concentrate in short times.** -/
theorem exists_integral_sliceEnergy_le (B E : ℝ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ > 0, δ ≤ r ∧ ∀ (z v : ℝ → MonopoleFloer.Field Y) (t₀ : ℝ), IsSmoothFamily z →
      (∀ t, IsSmoothField (v t)) →
      (∀ t ∈ Icc (t₀ - r) (t₀ + r), timeDeriv 1 z t = -gradient he u (fun _ => v t) (z t) ∧
        fieldNorm e 0 (v t) ≤ B * (√(∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e) + 1)) →
      ∫ t in (t₀ - r)..(t₀ + r), fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E →
      ∫ t in (t₀ - δ)..(t₀ + δ), (sliceEnergy he u (z t) + fieldNorm e 0 (timeDeriv 1 z t) ^ 2) ≤
        ε := by
  obtain ⟨C, hC0, hC⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 B
  obtain ⟨K, hK0, hK⟩ := exists_sq_le_fieldInner he hu hu0 B
  obtain ⟨L, hL0, hL⟩ := exists_abs_chernSimonsDirac_sub_le he u hu hu0
  set A := 64 * L * (1 + 2 * K) * √E + K * √(2 * r) with hA
  obtain ⟨δ, hδ, hδr, hδA⟩ := exists_integral_le_of_forall_le (A := A) (E := E)
    (ε := ε / (2 * (C + 1))) (by positivity) (by positivity) hr
  refine ⟨min δ (ε / (4 * (C + 1))), by positivity, (min_le_left _ _).trans hδr,
    fun z v t₀ hz hv hzv hE => ?_⟩
  set f := fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2
  have hf : Continuous f := continuous_fieldNorm_sq he (isSmoothFamily_timeDeriv hz 1) 0
  have hfs : ∀ t, √(f t) = fieldNorm e 0 (timeDeriv 1 z t) := fun t =>
    Real.sqrt_sq (Real.sqrt_nonneg _)
  have hg : ∀ t ∈ Icc (t₀ - r) (t₀ + r), fieldNorm e 0 (gradient he u (fun _ => v t) (z t)) =
      fieldNorm e 0 (timeDeriv 1 z t) := fun t ht => by
    rw [(hzv t ht).1]
    simp [fieldNorm, derivNormSq]
  have hle : ∀ s t, t₀ - r ≤ s → s ≤ t → t ≤ t₀ + r →
      ∫ τ in s..t, f τ ≤ A * (1 + √(f s) + √(f t)) * √(t - s) := fun s t hs hst ht => by
    have hmem : ∀ τ ∈ Icc s t, τ ∈ Icc (t₀ - r) (t₀ + r) := fun τ hτ =>
      ⟨hs.trans hτ.1, hτ.2.trans ht⟩
    have hW : ∀ τ, HasDerivAt (fun τ => chernSimonsDirac he u (z τ))
        (fieldInner e (gradient he u (fun _ => 0) (z τ)) (timeDeriv 1 z τ)) τ := fun τ =>
      (isGradientOf_chernSimonsDirac he u hu hu0).hasDerivAt_comp he
        (isSmoothMap_gradient (contMDiff_direction he u hu hu0) fun _ _ _ =>
          ⟨contMDiff_const, contMDiff_const⟩) hz τ
    have hH : ∀ τ, HasDerivAt
        (fun τ => (∫ σ in s..τ, f σ) + 16 * chernSimonsDirac he u (z τ) - K * τ)
        (f τ + 16 * fieldInner e (gradient he u (fun _ => 0) (z τ)) (timeDeriv 1 z τ) - K * 1) τ :=
      fun τ => ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).add
          ((hW τ).const_mul 16)).sub ((hasDerivAt_id τ).const_mul K)
    have h1 := antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun τ _ => (hH τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hH τ).differentiableAt.differentiableWithinAt) (fun τ hτ => by
        rw [interior_Icc] at hτ
        have hτ' := hmem τ (Ioo_subset_Icc_self hτ)
        have h2 := (hK _ _ (isSmoothField_slice hz τ) (hv τ) (hzv τ hτ').2).1
        rw [hg τ hτ'] at h2
        have h3 : fieldInner e (gradient he u (fun _ => 0) (z τ)) (timeDeriv 1 z τ) =
            -fieldInner e (gradient he u (fun _ => 0) (z τ))
              (gradient he u (fun _ => v τ) (z τ)) := by
          rw [(hzv τ hτ').1, fieldInner, fieldInner, ← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp [Fin.sum_univ_three]
          ring
        rw [(hH τ).deriv, h3]
        linarith) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
    simp only [intervalIntegral.integral_same, zero_add] at h1
    -- the distance of the ends
    have hd : fieldNorm e 0 (z t - z s) ≤ 4 * (√(t - s) * √E) := by
      refine (fieldNorm_sub_le_integral he hz hst).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hc : Continuous fun τ => fieldNorm e 0 (timeDeriv 1 z τ) :=
        continuous_fieldNorm_family he (isSmoothFamily_timeDeriv hz 1) 0
      have h2 := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (Ioc s t)) (f := fun _ => 1)
        (g := fun τ => fieldNorm e 0 (timeDeriv 1 z τ)) (memLp_const 1)
        ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 (hf.intervalIntegrable s t).1)
      simp only [one_mul, one_pow, ← intervalIntegral.integral_of_le hst,
        intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        ((intervalIntegral.integral_mono_interval hs hst ht (ae_of_all _ fun τ => sq_nonneg _)
          (hf.intervalIntegrable _ _)).trans hE)) (Real.sqrt_nonneg _))
    have h2 := hL _ _ (isSmoothField_slice hz s) (isSmoothField_slice hz t)
    have h3 := (hK _ _ (isSmoothField_slice hz s) (hv s) (hzv s (hmem s ⟨le_rfl, hst⟩)).2).2
    have h4 := (hK _ _ (isSmoothField_slice hz t) (hv t) (hzv t (hmem t ⟨hst, le_rfl⟩)).2).2
    rw [hg s (hmem s ⟨le_rfl, hst⟩), ← hfs] at h3
    rw [hg t (hmem t ⟨hst, le_rfl⟩), ← hfs] at h4
    have h5 : t - s ≤ √(2 * r) * √(t - s) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have h6 : 0 ≤ fieldNorm e 0 (z t - z s) := Real.sqrt_nonneg _
    have h7 := Real.sqrt_nonneg (f s)
    have h8 := Real.sqrt_nonneg (f t)
    have h9 := Real.sqrt_nonneg (t - s)
    have h10 := (abs_le.1 h2).1
    generalize fieldNorm e 0 (gradient he u (fun _ => 0) (z s)) = a at *
    generalize fieldNorm e 0 (gradient he u (fun _ => 0) (z t)) = b at *
    generalize √(f s) = p at *
    generalize √(f t) = q at *
    generalize √(t - s) = D at *
    have h11 : L * (1 + a + b) * fieldNorm e 0 (z t - z s) ≤
        L * ((1 + 2 * K) * (1 + p + q)) * (4 * (D * √E)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hL0) hd h6 (by positivity)
      nlinarith [mul_nonneg hK0 h7, mul_nonneg hK0 h8]
    have h12 : K * (t - s) ≤ K * √(2 * r) * (1 + p + q) * D := by
      have h13 := mul_le_mul_of_nonneg_left h5 hK0
      have h14 : 0 ≤ K * √(2 * r) * (p + q) * D := by positivity
      linarith
    have h13 : A * (1 + p + q) * D = 16 * (L * ((1 + 2 * K) * (1 + p + q)) * (4 * (D * √E))) +
        K * √(2 * r) * (1 + p + q) * D := by
      rw [hA]
      ring
    linarith
  have h1 := hδA f t₀ hf (fun t => sq_nonneg _) hle hE
  set δ' := min δ (ε / (4 * (C + 1)))
  have hδ' : 0 < δ' := by positivity
  have h2 : ∫ t in (t₀ - δ')..(t₀ + δ'), (sliceEnergy he u (z t) + f t) ≤
      ∫ t in (t₀ - δ')..(t₀ + δ'), (C + 1) * (1 + f t) := by
    refine intervalIntegral.integral_mono_on (by linarith) (((continuous_integral_frameVolume he
      (continuous_sliceDensity he (contMDiff_direction he u hu hu0) hz)).add hf).intervalIntegrable
        _ _) ((continuous_const.mul (continuous_const.add hf)).intervalIntegrable _ _) fun t ht => ?_
    have ht' : t ∈ Icc (t₀ - r) (t₀ + r) :=
      ⟨by linarith [ht.1, min_le_left δ (ε / (4 * (C + 1)))],
        by linarith [ht.2, min_le_left δ (ε / (4 * (C + 1)))]⟩
    have h3 := hC _ _ (isSmoothField_slice hz t) (hv t) (hzv t ht').2
    rw [hg t ht'] at h3
    rw [add_one_mul]
    exact add_le_add h3 (le_add_of_nonneg_left zero_le_one)
  refine h2.trans ?_
  have h3 : ∫ t in (t₀ - δ')..(t₀ + δ'), f t ≤ ε / (2 * (C + 1)) :=
    (intervalIntegral.integral_mono_interval (by linarith [min_le_left δ (ε / (4 * (C + 1)))])
      (by linarith) (by linarith [min_le_left δ (ε / (4 * (C + 1)))])
        (ae_of_all _ fun τ => sq_nonneg _) (hf.intervalIntegrable _ _)).trans h1
  have h4 : δ' ≤ ε / (4 * (C + 1)) := min_le_right _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (hf.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h5 : (t₀ + δ' - (t₀ - δ')) + ∫ t in (t₀ - δ')..(t₀ + δ'), f t ≤ ε / (C + 1) := by
    have h6 : ε / (C + 1) = 2 * (ε / (4 * (C + 1))) + ε / (2 * (C + 1)) := by
      field_simp
      ring
    linarith
  exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq
    (mul_div_cancel₀ ε (by positivity))

end FurtherProofs.MonopoleKnot
