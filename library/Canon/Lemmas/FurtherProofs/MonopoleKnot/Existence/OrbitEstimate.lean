/-
The gradient near a zero, on pairs with co-closed one-form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.CoclosedEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.PairJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Suitable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# The gradient near a zero

Near a zero of the gradient of an exact perturbation of the Chern-Simons-Dirac functional where the
linearised equations have no kernel, the gradient bounds the distance from the gauge orbit of the
zero. The distance is measured on the pairs whose difference from the zero has co-closed one-form
and whose spinor is orthogonal to the constant gauge direction. Non-degenerate monopoles are such
zeros.

## Main definitions and results

* `FurtherProofs.MonopoleKnot.IsInjectiveAt`: the linearised equations have no kernel.
* `FurtherProofs.MonopoleKnot.IsInjectiveAt.exists_norm_sub_le`: **the gradient bounds the
  distance** from the zero in the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten
open MonopoleFloer (IsSmoothField gradient fieldDerivative fieldNorm IsTame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A linear bound holds for small vectors after adding a term of second order. -/
theorem exists_norm_le_add_quadratic {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : X →L[ℝ] Z) (Q : X →L[ℝ] X →L[ℝ] Z) {C : ℝ}
    (hC : 0 ≤ C) : ∃ r > 0, ∀ h, ‖h‖ ≤ C * ‖D h‖ → ‖h‖ ≤ r → ‖h‖ ≤ 2 * C * ‖D h + Q h h‖ := by
  refine ⟨1 / (2 * (C * ‖Q‖ + 1)), by positivity, fun h h1 hr => ?_⟩
  have h2 : ‖D h‖ ≤ ‖D h + Q h h‖ + ‖Q‖ * ‖h‖ * ‖h‖ :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right (by
      rw [sub_add_cancel_left, norm_neg]
      exact Q.le_opNorm₂ h h) _)
  have h3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ C * ‖Q‖ + 1 by positivity)
  have h4 : (C * ‖Q‖ + 1) * (1 / (2 * (C * ‖Q‖ + 1))) = 1 / 2 := by field_simp
  have h5 : C * ‖Q‖ * ‖h‖ ≤ 1 / 2 := by linarith [norm_nonneg h]
  have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg h)
  have h7 := mul_le_mul_of_nonneg_left h2 hC
  linarith

section Kernel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

variable (he u q x) in
/-- The derivative of the gradient at `x` has no kernel on the variations with co-closed one-form
whose spinor is orthogonal to the constant gauge direction. -/
def IsInjectiveAt : Prop :=
  ∀ k, IsSmoothField k → fieldDerivative (gradient he u q) ![k] x = 0 →
    (∀ᵐ y ∂frameVolume e,
      ∑ i, (frameDeriv e i (fun z => k.1 z i) y + frameDivergence he i y * k.1 y i) = 0) →
    ∫ y, ⟪spinorSMul (direction he u y) Complex.I (x.2 y), k.2 y⟫ ∂frameVolume e = 0 → k = 0

/-- An exact one-form that is co-closed vanishes. -/
theorem eq_zero_of_exact_of_coclosed {k : Y → Fin 3 → ℝ} {f : Y → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hkf : ∀ y i, k y i = -2 * frameDeriv e i f y) (hdiv : ∀ᵐ y ∂frameVolume e,
      ∑ i, (frameDeriv e i (fun z => k z i) y + frameDivergence he i y * k y i) = 0) : k = 0 := by
  refine congrArg Prod.fst (eq_zero_of_fieldInner_self he (x := (k, 0)) ⟨hk, contMDiff_const⟩ ?_)
  have h3 := (integral_sum_frameDeriv_mul_eq_neg he (c := k)
    (fun i => (contMDiff_pi_space.1 hk i).of_le (by simp)) hf
    (HasCompactSupport.of_compactSpace _)).2
  have h4 : ∫ y, f y * ∑ i, (frameDeriv e i (fun z => k z i) y +
      frameDivergence he i y * k y i) ∂frameVolume e = 0 :=
    integral_eq_zero_of_ae (hdiv.mono fun y hy => by simp [hy])
  rw [h4, neg_zero] at h3
  have h5 : ∀ y, ⟪(0 : ℍ[ℝ]), 0⟫ + 1 / 4 * ∑ i, k y i * k y i =
      -(1 / 2) * ∑ i, frameDeriv e i f y * k y i := fun y => by
    simp only [inner_zero_left, zero_add, Fin.sum_univ_three, hkf]
    ring
  refine (integral_congr_ae (ae_of_all _ h5)).trans ?_
  rw [integral_const_mul, h3, mul_zero]

/-- At a non-degenerate monopole the linearised equations have no kernel. -/
theorem IsMonopole.isInjectiveAt [PreconnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsTame he u q) (hx : IsMonopole he u q x)
    (hN : MonopoleFloer.IsNondegenerate he u q (blowUp e x)) : IsInjectiveAt he u q x := by
  intro k hk h0 hdiv hi
  rw [isNondegenerate_iff hn hq.smooth hx.isCriticalPoint
    (isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero).2.ne',
    blowDown_blowUp he hx.smooth hx.spinor_ne_zero] at hN
  obtain ⟨f, hf, hkf⟩ := hN k hk ⟨0, contMDiff_const, by rw [h0, orbitDirection_zero]⟩
  have h1 : ∀ y i, k.1 y i = -2 * frameDeriv e i f y := fun y i => by rw [hkf]; rfl
  have h2 : ∀ y, k.2 y = f y • spinorSMul (direction he u y) Complex.I (x.2 y) := fun y => by
    rw [hkf]; rfl
  have h3 : k.1 = 0 := eq_zero_of_exact_of_coclosed hk.1 hf h1 hdiv
  have hd : ∀ i y, frameDeriv e i f y = 0 := fun i y => by
    have h4 := h1 y i
    rw [h3] at h4
    simpa using h4.symm
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨z⟩⟩
  · exact Prod.ext (funext fun y => hY.elim y) (funext fun y => hY.elim y)
  refine eq_zero_of_fieldInner_self he hk ?_
  have h4 : ∀ y, ⟪k.2 y, k.2 y⟫ + 1 / 4 * ∑ i, k.1 y i * k.1 y i =
      f z * ⟪spinorSMul (direction he u y) Complex.I (x.2 y), k.2 y⟫ := fun y => by
    rw [h3, ← real_inner_smul_left,
      ← eq_of_frameDeriv_eq_zero he (hf.mdifferentiable (by simp)) hd y z, ← h2]
    simp
  refine (integral_congr_ae (ae_of_all _ h4)).trans ?_
  rw [integral_const_mul, hi, mul_zero]

end Kernel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The equations at a smooth pair are bounded by the gradient. -/
theorem norm_value_le (hx : IsSmoothField x)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) {y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hy : ⇑y =ᵐ[frameVolume e] fun p =>
      seibergWittenAt he u (frameTwoForm he (exactForm he ξ)) p ((pairJet he hx).1 p)) :
    ‖y‖ ≤ 2 * fieldNorm e 0 (gradient he u (exactPerturbation he ξ) x) := by
  set g := gradient he u (exactPerturbation he ξ) x with hg
  have hgs : IsSmoothField g :=
    isSmoothField_apply (isSmoothMap_gradient hn (isTame_exactPerturbation (u := u) hξ).smooth) hx
  have h0 : 0 ≤ fieldNorm e 0 g := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (norm_nonneg y) (by positivity)).1 ?_
  rw [norm_sq_lp, mul_pow, MonopoleFloer.fieldNorm_zero_sq, ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp y).norm.integrable_sq ((MonopoleFloer.integrable_frameVolume he
    ((hgs.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hgs.1.continuous).pow 2))).const_mul _) ?_
  filter_upwards [hy, coeFn_pairJet hx] with p h1 h2
  rw [h1, h2, seibergWittenAt_exactForm hx, norm_neg, ← hg]
  have h3 : 0 ≤ ∑ i, g.1 p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : ‖(2 : ℝ) • g.2 p‖ ^ 2 = 4 * ‖g.2 p‖ ^ 2 := by
    rw [norm_smul, Real.norm_ofNat]
    ring
  rcases max_choice ‖(2 : ℝ) • g.2 p‖ ‖g.1 p‖ with h | h
  · rw [Prod.norm_def, doubledPair, h, h4]
    linarith
  · rw [Prod.norm_def, doubledPair, h]
    have h5 := norm_sq_le_sum_sq (g.1 p)
    linarith [sq_nonneg ‖g.2 p‖]

omit [T2Space Y] in
/-- The pairing of the spinor of a configuration with the constant gauge direction at a pair. -/
theorem exists_phaseFunctional (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) : ∃ π : Configuration he →L[ℝ] ℝ, ∀ h, π h =
      ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x.2 p), (h.1 p).1.1⟫ ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hg : MemLp (fun p => spinorSMul (direction he u p) Complex.I (x.2 p)) 2 (frameVolume e) :=
    (contMDiff_spinorSMul hn contMDiff_const hx.2).continuous.memLp_of_hasCompactSupport
      (.of_compactSpace _)
  refine ⟨innerSL ℝ hg.toLp ∘L (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).compLpL 2
    (frameVolume e) ∘L jetValue he _, fun h => ?_⟩
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [hg.coeFn_toLp, coeFn_jetValue he h,
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).coeFn_compLp (jetValue he _ h)] with p h1 h2 h3
  rw [h1]
  refine congrArg _ (h3.trans ?_)
  rw [h2]
  rfl

omit [T2Space Y] in
/-- The components of an exact perturbation are square integrable. -/
theorem memLp_exactForm (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) :
    MemLp (fun p => (fun k => frameTwoForm he (exactForm he ξ) p ![e (k + 1) p, e (k + 2) p] :
      Fin 3 → ℝ)) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  simp only [frameTwoForm_apply_succ]
  exact (contMDiff_exactForm hξ).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)

/-- The pairing of the configuration of a pair with the constant gauge direction. -/
theorem integral_inner_pairJet (hy : IsSmoothField y) (v : Y → ℍ[ℝ]) :
    ∫ p, ⟪v p, ((pairJet he hy).1 p).1.1⟫ ∂frameVolume e =
      2 * ∫ p, ⟪v p, y.2 p⟫ ∂frameVolume e := by
  rw [← integral_const_mul]
  refine integral_congr_ae ((coeFn_pairJet (he := he) hy).mono fun p hp => ?_)
  simp only [hp]
  exact real_inner_smul_right _ _ _

/-- Where the linearised equations have no kernel they bound the configurations with co-closed
one-form whose spinor is orthogonal to the constant gauge direction. -/
theorem IsInjectiveAt.exists_norm_le
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hx : IsSmoothField x)
    (hN : IsInjectiveAt he u (exactPerturbation he ξ) x)
    {D : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hD : ∀ h, ⇑(D h) =ᵐ[frameVolume e] fun p => tripleToPair (linearizationSymbol he u p
      (doubledPair x p).1 (doubledPair x p).2 (pairJetToTriple (h.1 p))))
    {π : Configuration he →L[ℝ] ℝ} (hπ : ∀ h, π h =
      ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x.2 p), (h.1 p).1.1⟫ ∂frameVolume e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ coclosedSlice he, π h = 0 → ‖h‖ ≤ C * ‖D h‖ := by
  have hn := contMDiff_direction he u hu.1 hu.2
  refine exists_norm_le_linearization (by simp) hu (contMDiff_doubledPair hx) hD
    fun w hw hwc hDw hπw => ?_
  obtain ⟨k, hk, rfl⟩ := exists_eq_doubledPair hw
  change pairJet he hk ∈ coclosedSlice he at hwc
  change D (pairJet he hk) = 0 at hDw
  change π (pairJet he hk) = 0 at hπw
  rw [hπ, integral_inner_pairJet] at hπw
  rw [hN k hk ?_ ?_ (by linarith), doubledPair_zero]
  · have := isOpenPosMeasure_frameVolume he
    refine doubledPair_injective ((((contMDiff_doubledPair (isSmoothField_fieldDerivative
      (isSmoothMap_gradient hn (isTame_exactPerturbation (u := u) hξ).smooth) hx
        hk)).continuous.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_).trans
          doubledPair_zero.symm)
    filter_upwards [hD (pairJet he hk), Lp.eq_zero_iff_ae_eq_zero.1 hDw,
      coeFn_pairJet (he := he) hk] with p h1 h2 h3
    rw [h1, h3] at h2
    exact neg_eq_zero.1 ((linearizationSymbol_doubledJet hx hk p).symm.trans h2)
  · filter_upwards [hwc, coeFn_pairJet (he := he) hk] with p h1 h2
    rwa [h2, doubledJet_eq hk] at h1

/-- **The gradient near a zero** where the linearised equations have no kernel bounds the distance
from it, for pairs whose difference has co-closed one-form and whose spinor is orthogonal to the
constant gauge direction. -/
theorem IsInjectiveAt.exists_norm_sub_le
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hx : IsSmoothField x)
    (h0 : gradient he u (exactPerturbation he ξ) x = 0)
    (hN : IsInjectiveAt he u (exactPerturbation he ξ) x) :
    ∃ r > 0, ∃ C : ℝ, ∀ (y : MonopoleFloer.Field Y) (hy : IsSmoothField y),
      pairJet he hy - pairJet he hx ∈ coclosedSlice he →
      ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x.2 p), y.2 p⟫ ∂frameVolume e = 0 →
      ‖pairJet he hy - pairJet he hx‖ ≤ r → ‖pairJet he hy - pairJet he hx‖ ≤
        C * fieldNorm e 0 (gradient he u (exactPerturbation he ξ) y) := by
  have hn := contMDiff_direction he u hu.1 hu.2
  obtain ⟨Q, D, -, hDe, hF⟩ := exists_monopoleMap (by simp) he hu.1 hu.2
  obtain ⟨F, hF0, -, hFe⟩ := hF _ (memLp_exactForm (he := he) hξ)
  obtain ⟨π, hπ⟩ := exists_phaseFunctional (he := he) hn hx
  have hFx : F (pairJet he hx) = 0 := by
    have h1 := norm_value_le hx hn hξ (hF0 _).1
    rwa [h0, fieldNorm_zero_right, mul_zero, norm_le_zero_iff] at h1
  obtain ⟨C, hC0, hC⟩ := hN.exists_norm_le hu hξ hx (D := D (pairJet he hx)) (fun h => by
    filter_upwards [hDe (pairJet he hx) h, coeFn_pairJet (he := he) hx] with p h1 h2
    rw [h1, h2]
    rfl) hπ
  obtain ⟨r, hr, hQ⟩ := exists_norm_le_add_quadratic (D (pairJet he hx)) Q hC0
  refine ⟨r, hr, 2 * C * 2, fun y hy hyc hyi hyr => ?_⟩
  have hπh : π (pairJet he hy - pairJet he hx) = 0 := by
    rw [map_sub, hπ, hπ, integral_inner_pairJet, integral_inner_pairJet, hyi, sub_eq_zero]
    simp only [real_inner_comm, inner_spinorSMul_I, integral_zero]
  have h1 := hFe (pairJet he hx) (pairJet he hy - pairJet he hx)
  rw [hFx, zero_add, add_sub_cancel] at h1
  refine (hQ _ (hC _ hyc hπh) hyr).trans ?_
  rw [← h1, mul_assoc (2 * C)]
  exact mul_le_mul_of_nonneg_left (norm_value_le hy hn hξ (hF0 _).1) (by positivity)

end FurtherProofs.MonopoleKnot
