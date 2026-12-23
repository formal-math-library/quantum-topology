/-
Monopole trajectories that stay near a stationary pair come to rest.
-/
import Canon.Lemmas.Analysis.ExponentialMaximum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Convex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Slow

/-!
# Trajectories near a stationary pair

Near a pair where the functional is Morse the square of the speed of a trajectory is a convex
function of the time.  So a trajectory that stays near this pair comes to rest and tends to its
limit exponentially, in all Sobolev norms of the pieces of length one of the cylinder.  The bounds
do not depend on the trajectory.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_pathNormNat_velocity_le`: the velocity decays.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_pathNormNat_sub_le`: the trajectory converges.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_pathNormNat_sub_le_of_tendsToField`: trajectories
  that tend to the pair.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open FarTopology.InstantonClosed (le_add_exp_of_sq_mul_le_deriv2)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A bounded function which is less than a multiple of its second derivative decays. -/
private theorem le_exp_of_sq_mul_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ t, 0 ≤ f t)
    {M μ T : ℝ} (hμ : 0 < μ) (hM : ∀ t ≥ T, f t ≤ M)
    (h : ∀ t > T, μ ^ 2 * f t ≤ iteratedDeriv 2 f t) {t : ℝ} (ht : T ≤ t) :
    f t ≤ M * Real.exp (-μ * (t - T)) := by
  have h1 (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have h2 (t : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
  have h3 : Tendsto (fun b => M * Real.exp (-μ * (t - T)) + M * Real.exp (-μ * (b - t))) atTop
      (𝓝 (M * Real.exp (-μ * (t - T)) + M * 0)) :=
    ((Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop (-t)
      tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hμ))).const_mul M).const_add _
  rw [mul_zero, add_zero] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [eventually_ge_atTop t] with b hb
  refine (le_add_exp_of_sq_mul_le_deriv2 (fun s _ => h1 s) (fun s _ => h2 s)
    (fun s hs => h s hs.1) (hf0 T) (hf0 b) ⟨ht, hb⟩).trans ?_
  gcongr
  exacts [hM T le_rfl, hM b (ht.trans hb)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x : MonopoleFloer.Field Y}
include hu hu0 hq

/-- The velocity of a trajectory near a stationary pair, at the times of the sign `σ`. -/
private theorem exists_velocity_le (hx : IsMorseAt he u q x) :
    ∃ ε > 0, ∃ δ > 0, ∀ k, ∃ C : ℝ, ∀ (σ T : ℝ) (z : ℝ → MonopoleFloer.Field Y), σ * σ = 1 →
      IsFlowOn he u (fun _ => q) {t | T ≤ σ * t} z →
      (∀ t, T ≤ σ * t → fieldNorm e 3 (z t - x) ≤ ε ∧ fieldNorm e k (z t - x) ≤ 1) →
      ∀ t, T + 3 ≤ σ * t →
        pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (-δ * (σ * t - T)) := by
  cases isEmpty_or_nonempty Y
  · refine ⟨1, one_pos, 1, one_pos, fun k => ⟨0, fun σ T z _ hz _ t _ => ?_⟩⟩
    have h0 : pathNormNat e k (fun s => timeDeriv 1 z (t + s)) = pathNormNat e k ((0 : ℝ) • z) :=
      congrArg _ (Subsingleton.elim _ _)
    rw [h0, pathNormNat_smul he k hz.1, abs_zero, zero_mul, zero_mul]
  have : ConnectedSpace Y := ⟨‹_›⟩
  obtain ⟨ε₁, hε₁, μ, hμ, hconv⟩ := hx.exists_convex_speed hu hu0 hq
  obtain ⟨ε₂, hε₂, B, hB, hgrad⟩ := exists_fieldNorm_gradient_near hu hu0 hq le_rfl hx.smooth
  have hg := isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth
  refine ⟨min (min ε₁ ε₂) 1, by positivity, μ / 2, by positivity, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_pathNormNat_velocity_le_localEnergy hu hu0 hq k
    (20 * B ^ 2 * Real.exp (3 * μ)) (1 + fieldNorm e k x)
  refine ⟨|C| * √(20 * B ^ 2 * Real.exp (3 * μ)), fun σ T z hσ hz h t ht => ?_⟩
  have hs := isSmoothField_slice hz.1
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1
  have hvs := isSmoothField_slice hv
  set f : ℝ → ℝ := fun t => fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_fieldInner he hv hv
  have hf0 (t : ℝ) : fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ 4 * f t :=
    fieldNorm_zero_sq_le_fieldInner he (hvs t)
  have hσ' (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, hσ, one_mul]
  -- the speed decays
  have h1 (t : ℝ) (ht : T ≤ σ * t) : f t ≤ B ^ 2 * Real.exp (-μ * (σ * t - T)) := by
    have hf1 (t : ℝ) : 0 ≤ f t := by
      linarith [hf0 t, sq_nonneg (fieldNorm e 0 (timeDeriv 1 z t))]
    have h2 := le_exp_of_sq_mul_le (f := fun t => f (σ * t)) (M := B ^ 2) (μ := μ) (T := T)
      (t := σ * t) (hfs.comp (contDiff_const.mul contDiff_id)) (fun t => hf1 _) hμ
      (fun t ht => ?_) (fun t ht => ?_) ht
    · simpa only [hσ'] using h2
    · obtain ⟨h5, -⟩ := h (σ * t) (by rwa [hσ'])
      have h3 := hgrad _ (hs (σ * t)) ((fieldNorm_mono (by norm_num) _).trans
        (h5.trans ((min_le_left _ _).trans (min_le_right _ _))))
      have h4 : fieldNorm e 0 (timeDeriv 1 z (σ * t)) ≤ B := by
        rw [hz.2 _ (by rwa [mem_ofPred_eq, hσ']), ← neg_one_smul ℝ,
          fieldNorm_smul he 0 (isSmoothField_apply hg (hs _)), abs_neg, abs_one, one_mul]
        rw [hx.gradient_eq_zero, sub_zero] at h3
        exact (fieldNorm_mono (Nat.zero_le _) _).trans (h3.trans
          (mul_le_of_le_one_right hB (h5.trans (min_le_right _ _))))
      rw [sq]
      exact (le_abs_self _).trans ((abs_fieldInner_le he (hvs _) (hvs _)).trans
        (mul_self_le_mul_self (Real.sqrt_nonneg _) h4))
    · rw [iteratedDeriv_comp_const_mul (contDiff_infty.1 hfs 2), sq σ, hσ]
      refine le_of_le_of_eq ?_ (one_mul _).symm
      refine hconv z _ hz.1 ?_ ((h _ (by rw [hσ']; exact ht.le)).1.trans
        ((min_le_left _ _).trans (min_le_left _ _)))
      have h5 : ∀ᶠ s in 𝓝 (σ * t), T < σ * s :=
        (continuous_const_mul σ).continuousAt.eventually
          (lt_mem_nhds (by simpa only [hσ'] using ht))
      exact h5.mono fun s hs => hz.2 s hs.le
  -- the energy decays
  have h2 : localEnergy e z t ≤
      (20 * B ^ 2 * Real.exp (3 * μ)) * Real.exp (-μ * (σ * t - T)) := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - 2) (b := t + 3)
      (f := fun s => fieldNorm e 0 (timeDeriv 1 z s) ^ 2)
      (C := 4 * (B ^ 2 * Real.exp (-μ * (σ * t - 3 - T)))) fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        have h4 : σ * t - 3 ≤ σ * s := by
          rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> linarith [hs.1, hs.2]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine (hf0 s).trans (mul_le_mul_of_nonneg_left ((h1 s (by linarith)).trans ?_) (by simp))
        have h5 : -μ * (σ * s - T) ≤ -μ * (σ * t - 3 - T) := by nlinarith
        gcongr
    refine (le_abs_self _).trans (h3.trans_eq ?_)
    rw [add_sub_sub_cancel, abs_of_pos (by norm_num), mul_assoc _ (Real.exp _), ← Real.exp_add]
    ring_nf
  have h3 : Real.exp (-μ * (σ * t - T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine (hC z t ⟨hz.1, fun s hs => hz.2 s ?_⟩
    (h2.trans (mul_le_of_le_one_right (by positivity) h3))
    ⟨t, ⟨by linarith, by linarith⟩, ?_⟩).trans ?_
  · rw [mem_ofPred_eq]
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> linarith [hs.1, hs.2]
  · have h4 := fieldNorm_add_le he k (x := z t - x) (y := x)
      ⟨(hs t).1.sub hx.smooth.1, (hs t).2.sub hx.smooth.2⟩ hx.smooth
    rw [sub_add_cancel] at h4
    exact h4.trans (add_le_add_left (h t (by linarith)).2 _)
  · have h4 : √(Real.exp (-μ * (σ * t - T))) = Real.exp (-(μ / 2) * (σ * t - T)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    rw [mul_assoc, ← h4, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul (le_abs_self C) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (abs_nonneg C)

/-- **A trajectory that stays near a pair where the functional is Morse comes to rest**
exponentially, with bounds which do not depend on the trajectory.  The path `z` is a trajectory
after its times are multiplied by the sign `σ`. -/
theorem IsMorseAt.exists_pathNormNat_velocity_le (hx : IsMorseAt he u q x) :
    ∃ ε > 0, ∃ δ > 0, ∀ k, ∃ C : ℝ, ∀ (σ T : ℝ) (z : ℝ → MonopoleFloer.Field Y), σ * σ = 1 →
      IsSmoothFamily z → IsFlowOn he u (fun _ => q) {t | T ≤ σ * t} (fun t => z (σ * t)) →
      (∀ t ≥ T, fieldNorm e 3 (z t - x) ≤ ε ∧ fieldNorm e k (z t - x) ≤ 1) → ∀ t ≥ T + 3,
        pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤ C * Real.exp (-δ * (t - T)) := by
  obtain ⟨ε, hε, δ, hδ, h1⟩ := exists_velocity_le hu hu0 hq hx
  refine ⟨ε, hε, δ, hδ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h1 k
  refine ⟨|C|, fun σ T z hσ hzs hz h t ht => ?_⟩
  have h2 := hC σ T _ hσ hz fun t ht => h _ ht
  have h3 (r : ℝ) (hr : t ≤ r) : C * Real.exp (-δ * (r - T)) ≤ |C| * Real.exp (-δ * (t - T)) := by
    have h4 : -δ * (r - T) ≤ -δ * (t - T) := by nlinarith
    gcongr
    exact le_abs_self C
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul] at h2
    exact (h2 t ht).trans (h3 t le_rfl)
  · have hv := MonopoleFloer.isSmoothFamily_timeDeriv hzs 1
    have h4 : (fun s => timeDeriv 1 (fun t => z (-1 * t)) (-t - 1 + s)) =
        (-1 : ℝ) • fun s => timeDeriv 1 z (t + (1 - s)) := funext fun s => by
      have h5 : t + (1 - s) = -(-t - 1 + s) := by ring
      simp only [neg_one_mul, Pi.smul_apply, neg_one_smul, h5, timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_comp_neg (fun s => (z s).1 y) _)
        (funext fun y => deriv_comp_neg (fun s => (z s).2 y) _)
    have h5 : IsSmoothFamily fun s => timeDeriv 1 z (t + s) :=
      isSmoothFamily_comp hv (contDiff_const.add contDiff_id)
    have h6 : IsSmoothFamily fun s => timeDeriv 1 z (t + (1 - s)) :=
      isSmoothFamily_comp h5 (contDiff_const.sub contDiff_id)
    have h7 := h2 (-t - 1) (by linarith)
    rw [h4, pathNormNat_smul he _ h6, abs_neg, abs_one, one_mul,
      pathNormNat_reverse he _ h5] at h7
    exact h7.trans (h3 _ (by linarith))

/-- **A trajectory that stays near a pair where the functional is Morse converges** exponentially,
with bounds which do not depend on the trajectory. -/
theorem IsMorseAt.exists_pathNormNat_sub_le (hx : IsMorseAt he u q x) :
    ∃ ε > 0, ∃ δ > 0, ∀ k, ∃ C : ℝ, ∀ (σ T : ℝ) (z : ℝ → MonopoleFloer.Field Y)
      (y : MonopoleFloer.Field Y), σ * σ = 1 → IsSmoothFamily z →
      IsFlowOn he u (fun _ => q) {t | T ≤ σ * t} (fun t => z (σ * t)) →
      (∀ t ≥ T, fieldNorm e 3 (z t - x) ≤ ε ∧ fieldNorm e (k + 2) (z t - x) ≤ 1) →
      IsSmoothField y → TendsToField e atTop z y → ∀ t ≥ T + 3,
        pathNormNat e k (fun s => z (t + s) - y) ≤ C * Real.exp (-δ * (t - T)) := by
  obtain ⟨ε, hε, δ, hδ, h1⟩ := hx.exists_pathNormNat_velocity_le hu hu0 hq
  refine ⟨ε, hε, δ, hδ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h1 (k + 2)
  obtain ⟨A, hA⟩ := exists_pathNormNat_sub_le_mul he k hδ
  refine ⟨A * C, fun σ T z y hσ hzs hz h hy hlim t ht => ?_⟩
  have h2 (t : ℝ) : C * Real.exp (-δ * (t - T)) = C * Real.exp (δ * T) * Real.exp (-δ * t) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  refine (hA z y (C * Real.exp (δ * T)) (T + 3) hzs hy hlim (fun t ht =>
    (hC σ T z hσ hzs hz h t ht).trans_eq (h2 t)) t ht).trans_eq ?_
  rw [mul_assoc A C, h2, mul_assoc]

/-- **A trajectory that tends to a pair where the functional is Morse** does so exponentially. -/
theorem IsMorseAt.exists_pathNormNat_sub_le_of_tendsToField (hx : IsMorseAt he u q x) {σ T : ℝ}
    (hσ : σ * σ = 1) {z : ℝ → MonopoleFloer.Field Y} (hzs : IsSmoothFamily z)
    (hz : IsFlowOn he u (fun _ => q) {t | T ≤ σ * t} fun t => z (σ * t))
    (h : TendsToField e atTop z x) : ∃ δ > 0, ∀ (k : ℕ) (a : ℝ), ∃ C : ℝ, ∀ t ≥ a,
      pathNormNat e k (fun s => z (t + s) - x) ≤ C * Real.exp (-δ * t) := by
  have h0 := (tendsToField_iff he (isSmoothField_slice hzs) hx.smooth).1 h
  obtain ⟨ε, hε, δ, hδ, h1⟩ := hx.exists_pathNormNat_velocity_le hu hu0 hq
  obtain ⟨y, -, hy, h2⟩ := exists_pathNormNat_sub_le_exp he hzs hδ fun k => by
    obtain ⟨C, hC⟩ := h1 k
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (((h0 3).eventually_le_const hε).and
      ((h0 k).eventually_le_const one_pos))
    refine ⟨C * Real.exp (δ * max T T'), max T T' + 3, fun t ht => (hC σ (max T T') z hσ hzs
      ⟨hz.1, fun t ht => hz.2 t (show T ≤ σ * t from (le_max_left _ _).trans ht)⟩
      (fun t ht => hT' t ((le_max_right _ _).trans ht)) t ht).trans_eq ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have h3 : y = x := Prod.ext
    (funext fun p => tendsto_nhds_unique (tendsto_of_tendsSmoothly hy.1 p)
      (tendsto_of_tendsSmoothly h.1 p))
    (funext fun p => tendsto_nhds_unique (tendsto_of_tendsSmoothly hy.2 p)
      (tendsto_of_tendsSmoothly h.2 p))
  exact ⟨δ, hδ, h3 ▸ h2⟩

end FurtherProofs.MonopoleKnot
