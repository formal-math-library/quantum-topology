/-
The second derivative of a function of layers of loops at its maximum.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFunction

/-!
# The second derivative at the maximum

Layers of loops round which a flat connection has the holonomy `1` or `-1` give a function which is
largest at the flat connection.  Its second derivative there is minus the mean square of the first
variations of the holonomies.

## Main results

* `FurtherProofs.PropertyP.IsFlatFamily.integral_inner_deriv_eq`: the second derivative.
* `FurtherProofs.PropertyP.IsFlatFamily.neg_integral_inner_deriv_le`: a bound for it.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The second variation of the real part of the transport over a period, if this transport is a
sign. -/
private theorem integral_inner_transportDeriv_add {a b : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b)
    (hp : Periodic b 1) (ha : IsImaginaryPath a) (hpa : Periodic a 1) {c : ℝ} (hc : c ^ 2 = 1)
    (h : transport b 1 = c) :
    ∫ s in (0 : ℝ)..1, (⟪transportDeriv (fun r => b (s + r)) (fun r => a (s + r)), a s⟫ +
      c * ‖transportDeriv (fun r => b (s + r)) (fun r => a (s + r))‖ ^ 2) = 0 := by
  have hd := (hb.dress ha).continuous
  have hcc : (c : ℍ[ℝ]) * c = 1 := by
    rw [← Quaternion.coe_mul, ← sq, hc, Quaternion.coe_one]
  have hpd : Periodic (dressed b a) 1 := fun s => by
    rw [hb.dressed_add_one hp hpa, h, Quaternion.star_coe, Quaternion.coe_commutes, mul_assoc, hcc,
      mul_one]
  set X := ∫ r in (0 : ℝ)..1, dressed b a r
  have h1 : ∀ s, transportDeriv (fun r => b (s + r)) (fun r => a (s + r)) =
      -(c • (transport b s * X * star (transport b s))) := fun s => by
    have h2 : dressed (fun r => b (s + r)) (fun r => a (s + r)) = fun r =>
        transport b s * dressed b a (s + r) * star (transport b s) := funext fun r => by
      rw [dressed, dressed, hb.transport_comp_add, star_mul, star_star]
      simp only [mul_assoc]
    have h3 : ∫ r in (0 : ℝ)..1, dressed b a (s + r) = X := by
      have h3 := hpd.intervalIntegral_add_eq s 0
      rw [intervalIntegral.integral_comp_add_left (dressed b a), add_zero, h3, zero_add]
    have hs : Continuous fun r => dressed b a (s + r) :=
      hd.comp (continuous_const.add continuous_id)
    have h4 := (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (transport b s)
      (star (transport b s))).intervalIntegral_comp_comm (hs.intervalIntegrable (μ := volume) 0 1)
    rw [transportDeriv, h2, hb.transport_comp_add_one hp, h, ← Quaternion.coe_commutes,
      mul_assoc (c : ℍ[ℝ]), hb.transport_mul_star, mul_one, ← Quaternion.coe_mul_eq_smul, ← h3]
    exact congrArg (fun v => -((c : ℍ[ℝ]) * v)) h4
  have h2 : ∀ s, ⟪transportDeriv (fun r => b (s + r)) (fun r => a (s + r)), a s⟫ +
      c * ‖transportDeriv (fun r => b (s + r)) (fun r => a (s + r))‖ ^ 2 =
        c * (‖X‖ ^ 2 - ⟪X, dressed b a s⟫) := fun s => by
    have h3 : ⟪transport b s * X * star (transport b s), a s⟫ = ⟪X, dressed b a s⟫ := by
      rw [Quaternion.inner_def, Quaternion.inner_def, dressed, mul_assoc, mul_assoc, re_mul_comm]
      simp only [star_mul, star_star, mul_assoc]
    rw [h1, norm_neg, norm_smul, norm_mul, norm_mul, Quaternion.norm_star, hb.norm_transport,
      inner_neg_left, real_inner_smul_left, h3, Real.norm_eq_abs, one_mul, mul_one, mul_pow, sq_abs,
      hc]
    ring
  simp only [h2]
  have h4 := (innerSL ℝ X).intervalIntegral_comp_comm (hd.intervalIntegrable (μ := volume) 0 1)
  simp only [innerSL_apply_apply] at h4
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_const.inner hd).intervalIntegrable _ _), h4, real_inner_self_eq_norm_sq]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}
  {κ : Type*} {L : κ → LoopLayer hf q} {c ε : ℝ} {B a : Fin 3 → N → ℍ[ℝ]}
  {S : SliceTerm hf q}

/-- The density of the second variation is integrable. -/
private theorem integrable_holonomyDeriv (L : LoopLayer hf q) (hB : IsConnection J q B)
    (ha : IsConnection J q a) (c : ℝ) :
    Integrable (fun y => c * L.weight y * ‖L.holonomyDeriv B a y‖ ^ 2) (frameVolume f) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hd := fun z hz => LoopLayer.contMDiffAt_holonomyDeriv (L := L) (z := z) hB.path ha.path hz
  have hc := (L.contMDiff_weight_smul (F := fun z => L.holonomyDeriv B a z.2 *
    conjugation (L.holonomyDeriv B a z.2)) fun z hz => contDiff_mul.contMDiff.contMDiffAt.comp z
      ((hd z hz).prodMk_space (conjugation.contMDiff.contMDiffAt.comp z (hd z hz)))).continuous.comp
        (Continuous.prodMk_right 0)
  refine (((realPart.continuous.comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul c).congr (.of_forall fun y => ?_)
  simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq, mul_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold J N] [CompactSpace N] in
private theorem sum_inner_termDeriv (L : LoopLayer hf q) (ha : IsConnection J q a) (y : N) :
    ∑ i, ⟪L.termDeriv B a i y, a i y⟫ =
      L.weight y * ⟪L.holonomyDeriv B a y, a L.direction y⟫ := by
  rw [Finset.sum_eq_single L.direction (fun i _ hi => by simp [LoopLayer.termDeriv, hi]) (by simp),
    LoopLayer.termDeriv, if_pos rfl, real_inner_smul_left, Quaternion.inner_def,
    Quaternion.inner_def]
  simp [(ha L.direction).2.1 y]

private theorem integrable_inner_termDeriv (L : LoopLayer hf q) (ht : IsTwist f q)
    (hB : IsConnection J q B) (ha : IsConnection J q a) :
    Integrable (fun y => ∑ i, ⟪L.termDeriv B a i y, a i y⟫) (frameVolume f) :=
  have := isLocallyFiniteMeasure_frameVolume hf
  (continuous_finsetSum _ fun i _ => ((L.sliceTerm ht).isConnection_deriv hB ha
    i).1.continuous.inner (ha i).1.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The second variation for one layer. -/
private theorem neg_integral_inner_termDeriv (L : LoopLayer hf q) (ht : IsTwist f q)
    (hB : IsConnection J q B) (ha : IsConnection J q a) (hc : c ^ 2 = 1) (h1 : L.speed = 1)
    (h : ∀ y ∈ L.region, L.holonomy B y = c) :
    -∫ y, ∑ i, ⟪L.termDeriv B a i y, a i y⟫ ∂frameVolume f =
      ∫ y, c * L.weight y * ‖L.holonomyDeriv B a y‖ ^ 2 ∂frameVolume f := by
  have hi := integrable_inner_termDeriv L ht hB ha
  have hi' := integrable_holonomyDeriv L hB ha c
  rw [neg_eq_iff_add_eq_zero, ← integral_add hi hi']
  refine L.integral_eq_zero (hi.add hi') (fun y hy => ?_) fun y hy => ?_
  · rw [sum_inner_termDeriv L ha, L.weight_eq_zero hy, mul_zero, zero_mul, zero_mul, add_zero]
  · have h2 : ∀ s, ∑ i, ⟪L.termDeriv B a i (L.flow s y), a i (L.flow s y)⟫ +
        c * L.weight (L.flow s y) * ‖L.holonomyDeriv B a (L.flow s y)‖ ^ 2 = L.weight y *
          (⟪transportDeriv (fun r => L.along B y (s + r)) (fun r => L.along a y (s + r)),
            L.along a y s⟫ + c * ‖transportDeriv (fun r => L.along B y (s + r))
              (fun r => L.along a y (s + r))‖ ^ 2) := fun s => by
      have h3 : a L.direction (L.flow s y) = L.along a y s := by
        rw [LoopLayer.along, h1, one_smul]
      rw [sum_inner_termDeriv L ha, L.weight_flow s hy, h3, LoopLayer.holonomyDeriv,
        LoopLayer.along_flow hy, LoopLayer.along_flow hy]
      ring
    simp only [h2]
    rw [intervalIntegral.integral_const_mul, integral_inner_transportDeriv_add
      (LoopLayer.isImaginaryPath_along hB hy) (LoopLayer.periodic_along ht.ne_zero hB hy)
      (LoopLayer.isImaginaryPath_along ha hy) (LoopLayer.periodic_along ht.ne_zero ha hy) hc
      (h y hy), mul_zero]

variable [Fintype κ]

/-- **The second derivative at the maximum.** -/
theorem IsFlatFamily.integral_inner_deriv_eq (h : IsFlatFamily L c B ε) (ht : IsTwist f q)
    (hS : ∀ A a, S.deriv A a = ∑ k, (L k).termDeriv A a) (ha : IsConnection J q a) :
    -∫ y, ∑ i, ⟪S.deriv B a i y, a i y⟫ ∂frameVolume f =
      ∑ k, ∫ y, c * (L k).weight y * ‖(L k).holonomyDeriv B a y‖ ^ 2 ∂frameVolume f := by
  have h1 : ∀ y, ∑ i, ⟪S.deriv B a i y, a i y⟫ =
      ∑ k, ∑ i, ⟪(L k).termDeriv B a i y, a i y⟫ := fun y => by
    rw [Finset.sum_comm]
    simp only [hS, Finset.sum_apply, sum_inner]
  simp only [h1]
  rw [integral_finsetSum _ fun k _ => integrable_inner_termDeriv (L k) ht h.isConnection ha,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => neg_integral_inner_termDeriv (L k) ht h.isConnection ha
    h.sq_eq_one (h.speed_eq_one k) (h.holonomy_eq k)

/-- The second derivative is small if the holonomies change slowly. -/
theorem IsFlatFamily.neg_integral_inner_deriv_le (h : IsFlatFamily L c B ε) (ht : IsTwist f q)
    (hS : ∀ A a, S.deriv A a = ∑ k, (L k).termDeriv A a) (ha : IsConnection J q a) {r : ℝ}
    (hr : ∀ k, ∀ y ∈ (L k).region, ‖(L k).holonomyDeriv B a y‖ ≤ r) :
    -∫ y, ∑ i, ⟪S.deriv B a i y, a i y⟫ ∂frameVolume f ≤
      Fintype.card κ * (frameVolume f).real univ * ε * r ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
  have h1 : ∀ k, ∫ y, c * (L k).weight y * ‖(L k).holonomyDeriv B a y‖ ^ 2 ∂frameVolume f ≤
      (frameVolume f).real univ * (ε * r ^ 2) := fun k => by
    rw [← smul_eq_mul, ← integral_const]
    refine integral_mono (integrable_holonomyDeriv (L k) h.isConnection ha c)
      (integrable_const _) fun y => ?_
    have h2 := h.weight_mem k y
    by_cases hy : y ∈ (L k).region
    · exact mul_le_mul h2.2 (pow_le_pow_left₀ (norm_nonneg _) (hr k y hy) 2) (by positivity)
        (h2.1.trans h2.2)
    · rw [(L k).weight_eq_zero hy, mul_zero, zero_mul]
      exact mul_nonneg (h2.1.trans h2.2) (sq_nonneg r)
  rw [h.integral_inner_deriv_eq ht hS ha]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end FurtherProofs.PropertyP
