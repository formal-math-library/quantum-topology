/-
The minimum of the radius on a disc is pulled to the centre of the ball.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fingers to the centre

A disc in the four-ball that is nearest to the centre at its parameter `0`, non-degenerately, is
pulled along the segment to the centre by a finger: it becomes linear near `0`, is unchanged
outside a small disc, and the radius grows along every ray of that disc, so that it gets no
further critical point.  The finger opens so slowly, along the logarithm of the radius, that its
slope does not beat the growth of the radius.

## Main results

* `Kirby.ExoticTrace.exists_fingerMove`: the finger.
-/

open Set Metric Function Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

/-- A step from `0` to `1` along the logarithm of the squared radius plus `a`, over a length
`L`. -/
def slowStep (a L : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((Real.log (‖z‖ ^ 2 + a) - Real.log (3 * a)) / L)

/-- A cut-off that is `1` up to the squared radius `a / 2` and `0` from `a` on. -/
def nearCentre (a : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (2 - 2 * ‖z‖ ^ 2 / a)

variable {a L : ℝ} {z : ℂ}

theorem slowStep_eq_zero (ha : 0 < a) (hL : 0 < L) (hz : ‖z‖ ^ 2 ≤ 2 * a) :
    slowStep a L z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hL.le)
  rw [sub_nonpos]
  exact Real.log_le_log (by positivity) (by linarith)

theorem slowStep_eq_one (ha : 0 < a) (hL : 0 < L) (hz : 3 * a * Real.exp L ≤ ‖z‖ ^ 2) :
    slowStep a L z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div hL).2 ?_)
  have h : Real.log (3 * a * Real.exp L) ≤ Real.log (‖z‖ ^ 2 + a) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero L), Real.log_exp] at h
  linarith

theorem nearCentre_eq_one (ha : 0 < a) (hz : ‖z‖ ^ 2 ≤ a / 2) : nearCentre a z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 * ‖z‖ ^ 2 / a ≤ 1 := by rw [div_le_one ha]; linarith
  linarith

theorem nearCentre_eq_zero (ha : 0 < a) (hz : a ≤ ‖z‖ ^ 2) : nearCentre a z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ 2 * ‖z‖ ^ 2 / a := by rw [le_div_iff₀ ha]; linarith
  linarith

theorem contDiff_slowStep (ha : 0 < a) (L : ℝ) : ContDiff ℝ ∞ (slowStep a L) :=
  Real.smoothTransition.contDiff.comp ((((contDiff_norm_sq ℝ).add contDiff_const).log
    fun z => by positivity).sub contDiff_const |>.div_const L)

theorem contDiff_nearCentre (a : ℝ) : ContDiff ℝ ∞ (nearCentre a) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const a))

theorem deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

/-- Along a ray the slow step rises, at most at the rate `4 / L`. -/
theorem fderiv_slowStep_self (ha : 0 < a) (hL : 0 < L) (z : ℂ) :
    0 ≤ fderiv ℝ (slowStep a L) z z ∧ fderiv ℝ (slowStep a L) z z ≤ 4 / L := by
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((Real.log (‖z‖ ^ 2 + a) - Real.log (3 * a)) / L)
  have hu := ((((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.add_const a).log (by positivity)).sub_const
    (Real.log (3 * a))).mul_const L⁻¹
  have h : HasFDerivAt (slowStep a L) _ z :=
    (hs.hasDerivAt.comp_hasFDerivAt z hu).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [slowStep, div_eq_mul_inv])
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, real_inner_self_eq_norm_sq,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : (‖z‖ ^ 2 + a)⁻¹ * (2 * ‖z‖ ^ 2) ≤ 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨mul_nonneg (deriv_smoothTransition_nonneg _) (by positivity), ?_⟩
  calc deriv Real.smoothTransition _ * (L⁻¹ * ((‖z‖ ^ 2 + a)⁻¹ * (2 * ‖z‖ ^ 2)))
      ≤ 2 * (L⁻¹ * 2) := mul_le_mul (Real.deriv_smoothTransition_le_two _)
        (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by norm_num)
    _ = 4 / L := by ring

/-- The differential of the cut-off is at most `8 r / a`. -/
theorem abs_fderiv_nearCentre_le (ha : 0 < a) (z v : ℂ) :
    |fderiv ℝ (nearCentre a) z v| ≤ 8 * ‖z‖ / a * ‖v‖ := by
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (2 - 2 * ‖z‖ ^ 2 / a)
  have hu := (((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_mul 2).mul_const a⁻¹).const_sub 2
  have h : HasFDerivAt (nearCentre a) _ z :=
    (hs.hasDerivAt.comp_hasFDerivAt z hu).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [nearCentre, div_eq_mul_inv])
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, abs_mul, abs_neg, abs_inv, abs_of_pos ha, abs_two,
    abs_of_nonneg (deriv_smoothTransition_nonneg _)]
  calc deriv Real.smoothTransition _ * (a⁻¹ * (2 * (2 * |⟪z, v⟫_ℝ|)))
      ≤ 2 * (a⁻¹ * (2 * (2 * (‖z‖ * ‖v‖)))) := mul_le_mul (Real.deriv_smoothTransition_le_two _)
        (by gcongr; exact abs_real_inner_le_norm z v) (by positivity) (by norm_num)
    _ = 8 * ‖z‖ / a * ‖v‖ := by ring

/-- The finger towards the centre on a map `d` with the linearization `A` at `0`. -/
def fingerMove (d : ℂ → EuclideanSpace ℝ (Fin 4)) (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (a L : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  d z - (1 - slowStep a L z) • d 0 - nearCentre a z • (d z - d 0 - A z)

variable {d : ℂ → EuclideanSpace ℝ (Fin 4)}

theorem contDiff_fingerMove (hd : ContDiff ℝ ∞ d) (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (ha : 0 < a) (L : ℝ) : ContDiff ℝ ∞ (fingerMove d A a L) :=
  (hd.sub ((contDiff_const.sub (contDiff_slowStep ha L)).smul contDiff_const)).sub
    ((contDiff_nearCentre a).smul ((hd.sub contDiff_const).sub A.contDiff))

/-- A left inverse of an injective linear map that kills a non-zero vector orthogonal to its
image. -/
theorem exists_leftInverse_apply_eq_zero {A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : Injective A) {p : EuclideanSpace ℝ (Fin 4)} (hp : p ≠ 0)
    (hperp : ∀ v, ⟪p, A v⟫_ℝ = 0) :
    ∃ T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ, (∀ v, T (A v) = v) ∧ T p = 0 := by
  set B : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    A.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ p) with hBdef
  have hB : LinearMap.ker B = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have hx' : A x.1 + x.2 • p = 0 := hx
    have h2 : x.2 = 0 := by
      have h := congrArg (fun y => ⟪p, y⟫_ℝ) hx'
      simp only [inner_add_right, hperp, inner_smul_right, inner_zero_right, zero_add,
        mul_eq_zero, inner_self_eq_zero, hp, or_false] at h
      exact h
    rw [h2, zero_smul, add_zero] at hx'
    exact Prod.ext (hA (hx'.trans A.map_zero.symm)) h2
  obtain ⟨S, hS⟩ := B.exists_leftInverse_of_injective hB
  refine ⟨LinearMap.toContinuousLinearMap ((LinearMap.fst ℝ ℂ ℝ).comp S), fun v => ?_, ?_⟩
  · have h := congrArg Prod.fst (LinearMap.congr_fun hS (v, (0 : ℝ)))
    simpa [B] using h
  · have h := congrArg Prod.fst (LinearMap.congr_fun hS ((0 : ℂ), (1 : ℝ)))
    simpa [B] using h

variable {A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)} {M : ℝ}

/-- Where the finger has closed, along a ray the radius grows. -/
theorem inner_inner_pos_of_open {p A₀ w w' : EuclideanSpace ℝ (Fin 4)} {r ν c β β' M : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hβ0 : 0 ≤ β')
    (hw : ν * r ^ 2 ≤ ⟪w, w'⟫_ℝ) (hd : c * r ^ 2 ≤ ⟪p + w, w'⟫_ℝ)
    (hperp : ⟪p, A₀⟫_ℝ = 0) (hR : ‖w - A₀‖ ≤ M * r ^ 2)
    (hsmall : β' * (‖p‖ * M) < min ν c) (hr : 0 < r) :
    0 < ⟪w + β • p, w' + β' • p⟫_ℝ := by
  have h1 : min ν c * r ^ 2 ≤ (1 - β) * ⟪w, w'⟫_ℝ + β * ⟪p + w, w'⟫_ℝ := by
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    calc min ν c * r ^ 2 = (1 - β) * (min ν c * r ^ 2) + β * (min ν c * r ^ 2) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) hr2).trans hw) (by linarith))
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) hr2).trans hd) hβ)
  have h2 : -(β' * (‖p‖ * M) * r ^ 2) ≤ β' * ⟪w, p⟫_ℝ := by
    have h := (abs_le.1 (abs_real_inner_le_norm p (w - A₀))).1
    rw [inner_sub_right, hperp, sub_zero, real_inner_comm] at h
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (norm_nonneg p)) hβ0
    have := mul_le_mul_of_nonneg_left h hβ0
    linarith
  have h3 : 0 ≤ β * β' * ⟪p, p⟫_ℝ := mul_nonneg (mul_nonneg hβ hβ0) real_inner_self_nonneg
  have h4 := mul_lt_mul_of_pos_right hsmall (pow_pos hr 2)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h1 ⊢
  nlinarith

/-- Near the linearization, along a ray the radius grows. -/
theorem le_inner_of_linear {A₀ x y : EuclideanSpace ℝ (Fin 4)} {r ν N C : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hC : 0 ≤ C) (hA : ν * r ^ 2 ≤ ‖A₀‖ ^ 2) (hA' : ‖A₀‖ ≤ N * r)
    (hx : ‖x‖ ≤ C * r ^ 2) (hy : ‖y‖ ≤ C * r ^ 2) (hr1 : r ≤ 1)
    (hsmall : (2 * N * C + C * C) * r ≤ ν / 2) : ν / 2 * r ^ 2 ≤ ⟪A₀ + x, A₀ + y⟫_ℝ := by
  have h1 := (abs_le.1 (abs_real_inner_le_norm A₀ y)).1
  have h2 := (abs_le.1 (abs_real_inner_le_norm x A₀)).1
  have h3 := (abs_le.1 (abs_real_inner_le_norm x y)).1
  have h4 : ‖A₀‖ * ‖y‖ ≤ N * r * (C * r ^ 2) := by gcongr
  have h5 : ‖x‖ * ‖A₀‖ ≤ C * r ^ 2 * (N * r) := by gcongr
  have h6 : ‖x‖ * ‖y‖ ≤ C * r ^ 2 * (C * r ^ 2) := by gcongr
  have h7 := mul_le_mul_of_nonneg_right hsmall (pow_pos hr 2).le
  have h8 : C * C * r ^ 2 * r ^ 2 ≤ C * C * r * r ^ 2 := by
    gcongr
    nlinarith
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
  nlinarith

/-- A second order bound for the rest of a smooth map near `0`. -/
theorem exists_rest_bound (hd : ContDiff ℝ ∞ d) :
    ∃ M, 0 ≤ M ∧ (∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ d z - fderiv ℝ d 0‖ ≤ M * ‖z‖) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖d z - d 0 - fderiv ℝ d 0 z‖ ≤ M * ‖z‖ ^ 2 := by
  obtain ⟨K, hK⟩ := (hd.fderiv_right (m := 1) (by norm_cast)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have h1 : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ d z - fderiv ℝ d 0‖ ≤ K * ‖z‖ := fun z hz => by
    simpa using hK.norm_sub_le (mem_closedBall_zero_iff.2 hz) h0
  refine ⟨K, K.2, h1, fun z hz => ?_⟩
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := d) (φ := fderiv ℝ d 0) (C := K * ‖z‖)
    (fun x _ => hd.differentiable (by simp) x)
    (fun x hx => (h1 x ((mem_closedBall_zero_iff.1 hx).trans hz)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) K.2))
    (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.2 le_rfl)
  simpa [pow_two, mul_assoc] using h

/-- The differential of the finger. -/
theorem hasFDerivAt_fingerMove (hd : ContDiff ℝ ∞ d) (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (ha : 0 < a) (L : ℝ) (z v : ℂ) :
    fderiv ℝ (fingerMove d A a L) z v = (1 - nearCentre a z) • (fderiv ℝ d z v - A v) + A v +
      fderiv ℝ (slowStep a L) z v • d 0 -
        fderiv ℝ (nearCentre a) z v • (d z - d 0 - A z) := by
  have h1 := (hd.differentiable (by simp) z).hasFDerivAt
  have h2 := ((contDiff_slowStep ha L).differentiable (by simp) z).hasFDerivAt
  have h3 := ((contDiff_nearCentre a).differentiable (by simp) z).hasFDerivAt
  have h := (h1.sub ((h2.const_sub 1).smul_const (d 0))).sub
    (h3.fun_smul ((h1.sub_const (d 0)).sub A.hasFDerivAt))
  rw [(h.congr_of_eventuallyEq (f₁ := fingerMove d A a L) (Eventually.of_forall fun _ => rfl)
    ).fderiv]
  simp only [sub_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.sub_apply]
  module

/-- A disc nearest to the centre at `0` keeps away from the segment to the centre outside every
neighbourhood of `0`. -/
theorem exists_segment_bound (hd : Continuous d) (hdi : InjOn d (closedBall 0 1))
    (hmin : ∀ z ∈ closedBall (0 : ℂ) 1, ‖d 0‖ ≤ ‖d z‖) (h0 : d 0 ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ z ∈ closedBall (0 : ℂ) 1, ρ ≤ ‖z‖ → ∀ t ∈ Icc (0 : ℝ) 1,
      η ≤ ‖d z - t • d 0‖ := by
  have hs : IsCompact ((closedBall (0 : ℂ) 1 \ ball 0 ρ) ×ˢ Icc (0 : ℝ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball).prod isCompact_Icc
  have hf : Continuous fun x : ℂ × ℝ => ‖d x.1 - x.2 • d 0‖ :=
    ((hd.comp continuous_fst).sub (continuous_snd.smul continuous_const)).norm
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ρ ≤ ‖z‖ → z ∈ closedBall (0 : ℂ) 1 \ ball 0 ρ :=
    fun z hz hz' => ⟨hz, fun h => (mem_ball_zero_iff.1 h).not_ge hz'⟩
  by_cases hne : ((closedBall (0 : ℂ) 1 \ ball 0 ρ) ×ˢ Icc (0 : ℝ) 1).Nonempty
  swap
  · exact ⟨1, one_pos, fun z hz hz' t ht => absurd ⟨(z, t), hmem z hz hz', ht⟩ hne⟩
  obtain ⟨x, hx, hxm⟩ := hs.exists_isMinOn hne hf.continuousOn
  obtain ⟨z₀, t₀⟩ := x
  obtain ⟨⟨hz₀, hz₀b⟩, ht₀⟩ := mem_prod.1 hx
  have hz₀' : ρ ≤ ‖z₀‖ := not_lt.1 fun h => hz₀b (mem_ball_zero_iff.2 h)
  refine ⟨‖d z₀ - t₀ • d 0‖, norm_pos_iff.2 fun he => ?_,
    fun z hz hz' t ht => isMinOn_iff.1 hxm (z, t) (mk_mem_prod (hmem z hz hz') ht)⟩
  have he' := sub_eq_zero.1 he
  have h := hmin z₀ hz₀
  rw [he', norm_smul, Real.norm_of_nonneg ht₀.1] at h
  have hp : 0 < ‖d 0‖ := norm_pos_iff.2 h0
  obtain rfl : t₀ = 1 := le_antisymm ht₀.2 (by nlinarith)
  rw [one_smul] at he'
  obtain rfl := hdi hz₀ (mem_closedBall_self zero_le_one) he'
  rw [norm_zero] at hz₀'
  linarith

/-- The factor of the rest is at most `1`. -/
theorem abs_one_sub_nearCentre_le (a : ℝ) (z : ℂ) : |1 - nearCentre a z| ≤ 1 := by
  have h1 : nearCentre a z ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ nearCentre a z := Real.smoothTransition.nonneg _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The differential of the rest of the finger is small near `0`. -/
theorem norm_fingerRest_le (ha : 0 < a) (hM : 0 ≤ M) {z : ℂ}
    (hM1 : ‖fderiv ℝ d z - A‖ ≤ M * ‖z‖) (hM2 : ‖d z - d 0 - A z‖ ≤ M * ‖z‖ ^ 2) (v : ℂ) :
    ‖(1 - nearCentre a z) • (fderiv ℝ d z v - A v) -
      fderiv ℝ (nearCentre a) z v • (d z - d 0 - A z)‖ ≤ 9 * M * ‖z‖ * ‖v‖ := by
  have hncd : |fderiv ℝ (nearCentre a) z v| * ‖z‖ ^ 2 ≤ 8 * ‖z‖ * ‖v‖ := by
    rcases le_or_gt ‖z‖ (√a) with h | h
    · have h2 : ‖z‖ ^ 2 ≤ a := by
        rw [← Real.sq_sqrt ha.le]
        gcongr
      calc |fderiv ℝ (nearCentre a) z v| * ‖z‖ ^ 2 ≤ 8 * ‖z‖ / a * ‖v‖ * a :=
            mul_le_mul (abs_fderiv_nearCentre_le ha z v) h2 (sq_nonneg _) (by positivity)
        _ = 8 * ‖z‖ * ‖v‖ := by field_simp
    · have he : nearCentre a =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
        refine nearCentre_eq_zero ha ?_
        rw [← Real.sq_sqrt ha.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg a) (le_of_lt hy) 2
      rw [he.fderiv_eq]
      simp
      positivity
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 - nearCentre a z) • (fderiv ℝ d z v - A v)‖ ≤ M * ‖z‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 * ‖fderiv ℝ d z v - A v‖ := by gcongr; exact abs_one_sub_nearCentre_le a z
      _ ≤ _ := by
        rw [one_mul]
        exact ((fderiv ℝ d z - A).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hM1 (norm_nonneg v))
  have h2 : ‖fderiv ℝ (nearCentre a) z v • (d z - d 0 - A z)‖ ≤ 8 * M * ‖z‖ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |fderiv ℝ (nearCentre a) z v| * (M * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hM2 (abs_nonneg _)
      _ = M * (|fderiv ℝ (nearCentre a) z v| * ‖z‖ ^ 2) := by ring
      _ ≤ M * (8 * ‖z‖ * ‖v‖) := mul_le_mul_of_nonneg_left hncd hM
      _ = _ := by ring
  linarith

/-- Along the rays the radius grows in the finger. -/
theorem inner_fderiv_fingerMove_pos (hd : ContDiff ℝ ∞ d) (ha : 0 < a) (hL : 0 < L) (hM : 0 ≤ M)
    {c ν : ℝ} (hperp : ⟪d 0, A z⟫_ℝ = 0) (hM1 : ‖fderiv ℝ d z - A‖ ≤ M * ‖z‖)
    (hM2 : ‖d z - d 0 - A z‖ ≤ M * ‖z‖ ^ 2) (hν : 0 < ν) (hA : ν * ‖z‖ ^ 2 ≤ ‖A z‖ ^ 2)
    (hz : 0 < ‖z‖)
    (hz1 : ‖z‖ ≤ 1) (hgrow : c * ‖z‖ ^ 2 ≤ ⟪d z, fderiv ℝ d z z⟫_ℝ)
    (hsmall : (2 * ‖A‖ * (9 * M) + 9 * M * (9 * M)) * ‖z‖ < ν / 2)
    (hslow : 4 / L * (‖d 0‖ * M) < min (ν / 2) c) :
    0 < ⟪fingerMove d A a L z, fderiv ℝ (fingerMove d A a L) z z⟫_ℝ := by
  have hR' : ‖fderiv ℝ d z z - A z‖ ≤ M * ‖z‖ ^ 2 := by
    have h := ((fderiv ℝ d z - A).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hM1 (norm_nonneg z))
    simpa [pow_two, mul_assoc] using h
  rw [hasFDerivAt_fingerMove hd A ha L z z]
  rcases le_or_gt (‖z‖ ^ 2) (2 * a) with hb | hb
  · have hs0 : slowStep a L z = 0 := slowStep_eq_zero ha hL hb
    have hs1 : fderiv ℝ (slowStep a L) z z = 0 := by
      have hlm : IsLocalMin (slowStep a L) z := Eventually.of_forall fun y => by
        rw [hs0]; exact Real.smoothTransition.nonneg _
      rw [hlm.fderiv_eq_zero]
      rfl
    have e : fingerMove d A a L z = A z + (1 - nearCentre a z) • (d z - d 0 - A z) := by
      rw [fingerMove, hs0]
      module
    rw [e, hs1, zero_smul, add_zero, show (1 - nearCentre a z) • (fderiv ℝ d z z - A z) + A z -
      fderiv ℝ (nearCentre a) z z • (d z - d 0 - A z) =
      A z + ((1 - nearCentre a z) • (fderiv ℝ d z z - A z) -
        fderiv ℝ (nearCentre a) z z • (d z - d 0 - A z)) by abel]
    refine lt_of_lt_of_le (by positivity) (le_inner_of_linear (C := 9 * M) hz (norm_nonneg _)
      (by positivity) hA (A.le_opNorm z) ?_
      ((norm_fingerRest_le ha hM hM1 hM2 z).trans_eq (by ring)) hz1 hsmall.le)
    · rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 1 * (M * ‖z‖ ^ 2) :=
            mul_le_mul (abs_one_sub_nearCentre_le a z) hM2 (norm_nonneg _) zero_le_one
        _ ≤ _ := by nlinarith [sq_nonneg ‖z‖]
  · have hn : nearCentre a z = 0 := nearCentre_eq_zero ha (by linarith)
    have hn' : fderiv ℝ (nearCentre a) z z = 0 := by
      have hlm : IsLocalMin (nearCentre a) z := Eventually.of_forall fun y => by
        rw [hn]; exact Real.smoothTransition.nonneg _
      rw [hlm.fderiv_eq_zero]
      rfl
    obtain ⟨hb0, hb4⟩ := fderiv_slowStep_self ha hL z
    have e : fingerMove d A a L z = (d z - d 0) + slowStep a L z • d 0 := by
      rw [fingerMove, hn]
      module
    rw [e, hn, hn', sub_zero, one_smul, zero_smul, sub_zero, sub_add_cancel]
    refine inner_inner_pos_of_open (r := ‖z‖) (ν := ν / 2) (c := c) (A₀ := A z) (M := M)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) hb0 ?_ ?_
      (hperp) hM2 ?_ hz
    · have h := le_inner_of_linear (C := 9 * M) (x := d z - d 0 - A z)
        (y := fderiv ℝ d z z - A z) hz (norm_nonneg A) (by positivity) hA (A.le_opNorm z)
        (hM2.trans (by gcongr; linarith)) (hR'.trans (by gcongr; linarith)) hz1 hsmall.le
      rwa [add_sub_cancel, add_sub_cancel] at h
    · rwa [add_sub_cancel]
    · exact lt_of_le_of_lt (by gcongr) hslow

/-- Near `0` the finger is injective and immersed: it is seen on the tangent plane. -/
theorem injOn_fingerMove (hd : ContDiff ℝ ∞ d) (ha : 0 < a) {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ}
    (hTA : ∀ v, T (A v) = v) (hTp : T (d 0) = 0) {ρ : ℝ} (hM : 0 ≤ M)
    (hM1 : ∀ z, ‖z‖ ≤ ρ → ‖fderiv ℝ d z - A‖ ≤ M * ‖z‖)
    (hM2 : ∀ z, ‖z‖ ≤ ρ → ‖d z - d 0 - A z‖ ≤ M * ‖z‖ ^ 2)
    (hsmall : ‖T‖ * (9 * M * ρ) ≤ 1 / 2) :
    InjOn (fingerMove d A a L) (closedBall 0 ρ) ∧
      ∀ z ∈ closedBall (0 : ℂ) ρ, Injective (fderiv ℝ (fingerMove d A a L) z) := by
  have hgd : ∀ z ∈ closedBall (0 : ℂ) ρ, HasFDerivWithinAt
      (fun z => T (fingerMove d A a L z) - z)
      (T.comp (fderiv ℝ (fingerMove d A a L) z) - .id ℝ ℂ) (closedBall 0 ρ) z := fun z _ =>
    ((T.hasFDerivAt.comp z ((contDiff_fingerMove hd A ha L).differentiable (by simp) z).hasFDerivAt
      ).sub (hasFDerivAt_id z)).hasFDerivWithinAt
  have hgb : ∀ z ∈ closedBall (0 : ℂ) ρ, ∀ v,
      ‖T (fderiv ℝ (fingerMove d A a L) z v) - v‖ ≤ 1 / 2 * ‖v‖ := by
    intro z hz v
    have hz' := mem_closedBall_zero_iff.1 hz
    set W := (1 - nearCentre a z) • (fderiv ℝ d z v - A v) -
      fderiv ℝ (nearCentre a) z v • (d z - d 0 - A z) with hWdef
    have e : fderiv ℝ (fingerMove d A a L) z v = W + A v + fderiv ℝ (slowStep a L) z v • d 0 := by
      rw [hasFDerivAt_fingerMove hd A ha L z v, hWdef]
      abel
    rw [e, map_add, map_add, hTA, map_smul, hTp, smul_zero, add_zero, add_sub_cancel_right]
    calc ‖T W‖ ≤ ‖T‖ * ‖W‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (9 * M * ρ * ‖v‖) := mul_le_mul_of_nonneg_left
        ((norm_fingerRest_le ha hM (hM1 z hz') (hM2 z hz') v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' (by positivity))
            (norm_nonneg v))) (norm_nonneg T)
      _ = ‖T‖ * (9 * M * ρ) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg v)
  refine ⟨fun z hz w hw e => ?_, fun z hz => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  · have h := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (C := 1 / 2) hgd (fun x hx => ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
        simpa using hgb x hx v) hz hw
    simp only [e, sub_sub_sub_cancel_left] at h
    rw [norm_sub_rev] at h
    by_contra hne
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))]
  · have h := hgb z hz v
    rw [hv, map_zero, zero_sub, norm_neg] at h
    exact norm_eq_zero.1 (by linarith [norm_nonneg v])

/-- Near `0` the finger stays near the segment. -/
theorem norm_fingerMove_sub_le (hM : 0 ≤ M) {δ : ℝ} (hδ : δ ≤ 1) (hz : ‖z‖ ≤ δ)
    (hM2 : ‖d z - d 0 - A z‖ ≤ M * ‖z‖ ^ 2) :
    ‖fingerMove d A a L z - slowStep a L z • d 0‖ ≤ (‖A‖ + M) * δ := by
  have e : fingerMove d A a L z - slowStep a L z • d 0 =
      A z + (1 - nearCentre a z) • (d z - d 0 - A z) := by
    simp only [fingerMove]
    module
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((A.le_opNorm z).trans (by gcongr)) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ 1 * (M * δ ^ 2) :=
        mul_le_mul (abs_one_sub_nearCentre_le a z) (hM2.trans (by gcongr)) (norm_nonneg _)
          zero_le_one
    _ ≤ M * δ := by
      rw [one_mul]
      gcongr
      nlinarith [norm_nonneg z]

/-- Near `0` the finger is linear. -/
theorem fingerMove_eventuallyEq (ha : 0 < a) (hL : 0 < L) :
    fingerMove d A a L =ᶠ[𝓝 0] A := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < √(a / 2) by positivity)] with z hz
  have hz2 : ‖z‖ ^ 2 ≤ a / 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ a / 2 by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2
  rw [fingerMove, slowStep_eq_zero ha hL (by linarith), nearCentre_eq_one ha hz2]
  module

/-- An injective linear map of the plane is bounded below. -/
theorem le_norm_apply_sq {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ} (hTA : ∀ v, T (A v) = v) (z : ℂ) :
    ((‖T‖ + 1) ^ 2)⁻¹ * ‖z‖ ^ 2 ≤ ‖A z‖ ^ 2 := by
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
  gcongr
  calc ‖z‖ = ‖T (A z)‖ := by rw [hTA]
    _ ≤ ‖T‖ * ‖A z‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * ‖A z‖ := by gcongr; linarith

/-- The finger for given bounds. -/
theorem exists_fingerMove_of_bounds (hd : ContDiff ℝ ∞ d) (hdi : InjOn d (closedBall 0 1))
    (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z))
    (hdin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1) (hperp : ∀ v, ⟪d 0, A v⟫_ℝ = 0)
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ}
    (hTA : ∀ v, T (A v) = v) (hTp : T (d 0) = 0) {ρ η c ν : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hν : 0 < ν) (hc : 0 < c) (hA : ∀ z, ν * ‖z‖ ^ 2 ≤ ‖A z‖ ^ 2)
    (hM1 : ∀ z, ‖z‖ ≤ ρ → ‖fderiv ℝ d z - A‖ ≤ M * ‖z‖)
    (hM2 : ∀ z, ‖z‖ ≤ ρ → ‖d z - d 0 - A z‖ ≤ M * ‖z‖ ^ 2)
    (hgrow : ∀ z, ‖z‖ ≤ ρ → c * ‖z‖ ^ 2 ≤ ⟪d z, fderiv ℝ d z z⟫_ℝ)
    (hsmall : ‖T‖ * (9 * M * ρ) ≤ 1 / 2)
    (hsmall' : (2 * ‖A‖ * (9 * M) + 9 * M * (9 * M)) * ρ < ν / 2) (hη : 0 < η)
    (hfar : ∀ z ∈ closedBall (0 : ℂ) 1, ρ ≤ ‖z‖ → ∀ t ∈ Icc (0 : ℝ) 1, η ≤ ‖d z - t • d 0‖) :
    ∃ (F : ℂ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ ContDiff ℝ ∞ F ∧
      (∀ z, δ ≤ ‖z‖ → F z = d z) ∧ InjOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ F z)) ∧ (∀ z, ‖z‖ < 1 → ‖F z‖ < 1) ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ δ → 0 < ⟪F z, fderiv ℝ F z z⟫_ℝ) ∧ F =ᶠ[𝓝 0] A := by
  obtain ⟨L, hL, hslow⟩ : ∃ L, 0 < L ∧ 4 / L * (‖d 0‖ * M) < min (ν / 2) c := by
    refine ⟨(4 * (‖d 0‖ * M) + 1) / min (ν / 2) c, by positivity, ?_⟩
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < min (ν / 2) c by positivity]
  have hp1 : 0 < 1 - ‖d 0‖ := sub_pos.2 (hdin 0 (by simp))
  obtain ⟨δ, hδ, hδρ, hδη, hδp⟩ : ∃ δ, 0 < δ ∧ δ ≤ ρ ∧ (‖A‖ + M) * δ < η ∧
      (‖A‖ + M) * δ < 1 - ‖d 0‖ := by
    have hK : 0 < ‖A‖ + M + 1 := by positivity
    refine ⟨min ρ (min η (1 - ‖d 0‖) / (‖A‖ + M + 1)), by positivity, min_le_left _ _, ?_⟩
    set δ := min ρ (min η (1 - ‖d 0‖) / (‖A‖ + M + 1)) with hδdef
    have h : δ * (‖A‖ + M + 1) ≤ min η (1 - ‖d 0‖) :=
      (le_div_iff₀ hK).1 (min_le_right _ _)
    have hδ : 0 < δ := by positivity
    have := h.trans (min_le_left _ _)
    have := h.trans (min_le_right _ _)
    constructor <;> nlinarith
  obtain ⟨a, ha, ha3, haδ⟩ : ∃ a, 0 < a ∧ 3 * a * Real.exp L = δ ^ 2 ∧ a ≤ δ ^ 2 := by
    refine ⟨δ ^ 2 / (3 * Real.exp L), by positivity, by field_simp, div_le_self (sq_nonneg δ) ?_⟩
    linarith [Real.one_le_exp hL.le]
  have hout : ∀ z, δ ≤ ‖z‖ → fingerMove d A a L z = d z := fun z hz => by
    have hz2 := pow_le_pow_left₀ hδ.le hz 2
    simp [fingerMove, slowStep_eq_one ha hL (ha3.le.trans hz2),
      nearCentre_eq_zero ha (haδ.trans hz2)]
  obtain ⟨hinj, himm⟩ := injOn_fingerMove (L := L) hd ha hTA hTp hM hM1 hM2 hsmall
  have hnear : ∀ z, ‖z‖ ≤ δ →
      ‖fingerMove d A a L z - slowStep a L z • d 0‖ ≤ (‖A‖ + M) * δ := fun z hz =>
    norm_fingerMove_sub_le hM (by linarith) hz (hM2 z (hz.trans hδρ))
  have hcross : ∀ z w : ℂ, w ∈ closedBall (0 : ℂ) 1 → ‖z‖ < δ → ρ < ‖w‖ →
      fingerMove d A a L z ≠ fingerMove d A a L w := fun z w hw hz hwρ e => by
    have h := hfar w hw hwρ.le (slowStep a L z)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [← hout w (hδρ.trans hwρ.le), ← e] at h
    linarith [hnear z hz.le]
  refine ⟨fingerMove d A a L, δ, hδ, hδρ.trans_lt hρ1, contDiff_fingerMove hd A ha L, hout,
    fun z hz w hw e => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz0 hz => ?_,
    fingerMove_eventuallyEq ha hL⟩
  · rcases le_or_gt ‖z‖ ρ with h1 | h1 <;> rcases le_or_gt ‖w‖ ρ with h2 | h2
    · exact hinj (mem_closedBall_zero_iff.2 h1) (mem_closedBall_zero_iff.2 h2) e
    · rcases lt_or_ge ‖z‖ δ with h3 | h3
      · exact absurd e (hcross z w hw h3 h2)
      · exact hdi hz hw (by rwa [hout z h3, hout w (hδρ.trans h2.le)] at e)
    · rcases lt_or_ge ‖w‖ δ with h3 | h3
      · exact absurd e.symm (hcross w z hz h3 h1)
      · exact hdi hz hw (by rwa [hout z (hδρ.trans h1.le), hout w h3] at e)
    · exact hdi hz hw (by rwa [hout z (hδρ.trans h1.le), hout w (hδρ.trans h2.le)] at e)
  · rcases le_or_gt ‖z‖ ρ with h | h
    · exact himm z (mem_closedBall_zero_iff.2 h)
    · have he : fingerMove d A a L =ᶠ[𝓝 z] d := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show δ < ‖z‖ by linarith)] with y hy
        exact hout y (le_of_lt hy)
      rw [he.fderiv_eq]
      exact hdd z hz
  · rcases le_or_gt δ ‖z‖ with h | h
    · rw [hout z h]
      exact hdin z hz
    · have h1 : ‖slowStep a L z • d 0‖ ≤ ‖d 0‖ := by
        rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ slowStep a L z from
          Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      have h2 := norm_le_norm_add_norm_sub' (fingerMove d A a L z) (slowStep a L z • d 0)
      linarith [hnear z h.le]
  · have hzρ : ‖z‖ ≤ ρ := hz.trans hδρ
    refine inner_fderiv_fingerMove_pos hd ha hL hM (hperp z) (hM1 z hzρ) (hM2 z hzρ) hν (hA z)
      (norm_pos_iff.2 hz0) (by linarith) (hgrow z hzρ) (lt_of_le_of_lt ?_ hsmall') hslow
    gcongr

/-- **The finger to the centre.** -/
theorem exists_fingerMove (hd : ContDiff ℝ ∞ d) (hdi : InjOn d (closedBall 0 1))
    (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z))
    (hdin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1) (hmin : ∀ z ∈ closedBall (0 : ℂ) 1, ‖d 0‖ ≤ ‖d z‖)
    (h0 : d 0 ≠ 0) {c : ℝ} (hc : 0 < c)
    (hgrow : ∀ᶠ z in 𝓝 0, c * ‖z‖ ^ 2 ≤ ⟪d z, fderiv ℝ d z z⟫_ℝ) :
    ∃ (F : ℂ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ ContDiff ℝ ∞ F ∧
      (∀ z, δ ≤ ‖z‖ → F z = d z) ∧ InjOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ F z)) ∧ (∀ z, ‖z‖ < 1 → ‖F z‖ < 1) ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ δ → 0 < ⟪F z, fderiv ℝ F z z⟫_ℝ) ∧
      F =ᶠ[𝓝 0] fderiv ℝ d 0 := by
  have hperp : ∀ v, ⟪d 0, fderiv ℝ d 0 v⟫_ℝ = 0 := fun v => by
    have hl : IsLocalMin (fun z => ‖d z‖ ^ 2) 0 :=
      mem_of_superset (closedBall_mem_nhds (0 : ℂ) one_pos) fun z hz =>
        pow_le_pow_left₀ (norm_nonneg _) (hmin z hz) 2
    simpa using DFunLike.congr_fun
      (hl.hasFDerivAt_eq_zero (hd.differentiable (by simp) 0).hasFDerivAt.norm_sq) v
  obtain ⟨T, hTA, hTp⟩ := exists_leftInverse_apply_eq_zero
    (hdd 0 (mem_closedBall_self zero_le_one)) h0 hperp
  obtain ⟨M, hM, hM1, hM2⟩ := exists_rest_bound hd
  obtain ⟨r₀, hr₀, hgrow'⟩ := Metric.eventually_nhds_iff.1 hgrow
  set Q := 2 * ‖fderiv ℝ d 0‖ * (9 * M) + 9 * M * (9 * M)
  set ν := ((‖T‖ + 1) ^ 2)⁻¹
  have hν : 0 < ν := by positivity
  obtain ⟨ρ, hρ, hρ0, hρ1, hρT, hρQ⟩ : ∃ ρ, 0 < ρ ∧ ρ < r₀ ∧ ρ < 1 ∧
      ‖T‖ * (9 * M * ρ) ≤ 1 / 2 ∧ Q * ρ < ν / 2 := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < r₀ ∧ ρ < 1 ∧ ‖T‖ * (9 * M * ρ) < 1 / 2 ∧
        Q * ρ < ν / 2 := by
      have h1 : Tendsto (fun ρ => ‖T‖ * (9 * M * ρ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
      have h2 : Tendsto (fun ρ => Q * ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
      exact eventually_mem_nhdsWithin.and
        ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hr₀)).and
        ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds one_pos)).and
          ((h1.eventually (Iio_mem_nhds (by norm_num))).and
            (h2.eventually (Iio_mem_nhds (by positivity))))))
    obtain ⟨ρ, h0, h1, h2, h3, h4⟩ := h.exists
    exact ⟨ρ, h0, h1, h2, h3.le, h4⟩
  obtain ⟨η, hη, hfar⟩ := exists_segment_bound hd.continuous hdi hmin h0 hρ
  refine exists_fingerMove_of_bounds hd hdi hdd hdin hperp hTA hTp hM hρ hρ1 hν hc
    (le_norm_apply_sq hTA) (fun z hz => hM1 z (by linarith)) (fun z hz => hM2 z (by linarith))
    (fun z hz => hgrow' ?_) hρT hρQ hη hfar
  rw [dist_zero_right]
  linarith

end Kirby.ExoticTrace
