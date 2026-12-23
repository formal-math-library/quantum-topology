/-
Small slice terms vanish on solutions of the linearised equation at the trivial connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.KernelEstimate
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.VariationBound

/-!
# Small slice terms and the linearised equation

The equation of anti-self-duality on a manifold with a product end is perturbed by a slice term of
the end whose function is not negative, and whose second variation at the trivial connection is
bounded by a small multiple of the exterior derivative.  Then the derivative of the slice term is
small in the mean on one-forms of compact support on which the linearised equation is small.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.integral_mixed_le`: the mixed part of the
  exterior derivative.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.setIntegral_sum_norm_deriv_le`: the slice term.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ} {S : SliceTerm hf q}
  {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {a : Fin 4 → M → ℍ[ℝ]} {C : ℝ}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
/-- The second variation in the first unit of time. -/
theorem SliceTerm.HasVariationBound.integral_le {c : ℝ≥0} (hS : S.HasVariationBound he τ R j c)
    (ha : IsConnection I q a) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ t in s..1, S.secondVariation (fun i y => productForm R j a i.succ (t, y)) ≤
      c * ∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he a i k x‖ ^ 2 ∂frameVolume e := by
  rw [intervalIntegral.integral_of_le hs1]
  have h1 := (enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc s 1)) fun t =>
    S.secondVariation fun i y => productForm R j a i.succ (t, y)).trans
      ((lintegral_mono_set (Ioc_subset_Ioc_left hs)).trans (hS a ha))
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg c.coe_nonneg (integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _))] at h1
  exact (le_abs_self _).trans h1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- The components of a form along the slices are bounded by the form. -/
theorem IsProductEnd.sum_norm_sq_productForm_le (h : IsProductEnd G f e τ R j)
    (a : Fin 4 → M → ℍ[ℝ]) (p : ℝ × N) :
    ∑ i : Fin 3, ‖productForm R j a i.succ p‖ ^ 2 ≤ ∑ i, ‖a i (j p)‖ ^ 2 := by
  have h1 := sum_norm_sum_smul_sq (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem p.2)).1
    fun k => a k (j p)
  rw [Fin.sum_univ_succ] at h1
  rw [← h1]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The integral of the square of a form over the slices of a product end. -/
theorem IsProductEnd.integral_sum_norm_sq_le (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hτ : Continuous τ)
    (ht : IsTwist e q) (ht' : IsTwist f q) (ha : IsConnection I q a)
    (hac : ∀ i, HasCompactSupport (a i)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ r in s..t, ∫ y, ∑ i : Fin 3, ‖productForm R j a i.succ (r, y)‖ ^ 2 ∂frameVolume f ≤
      ∫ x, ∑ i, ‖a i x‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  have hi : Integrable (fun x => ∑ i, ‖a i x‖ ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => ((ha i).1.continuous.memLp_of_hasCompactSupport (p := 2)
      (hac i)).integrable_norm_pow two_ne_zero
  have hc : ∀ p : ℝ × N, p.1 ∈ Icc s t → ContinuousAt (fun p =>
      ∑ i : Fin 3, ‖productForm R j a i.succ p‖ ^ 2) p := fun p hp =>
    tendsto_finsetSum _ fun i _ => Filter.Tendsto.pow
      (hB.contMDiffAt i.succ p (hs.trans_le hp.1)).continuousAt.norm 2
  have hpos : ∀ r ∈ Ioc s t, r ∈ Ioi 0 := fun r hr => hs.trans hr.1
  obtain ⟨h1, h2⟩ := h.setIntegral_eq (F := fun x => ∑ i, ‖a i x‖ ^ 2) hf he measurableSet_Ioc hpos
    hτ.measurable hi.integrableOn
  rw [← integral_restrict_prod_eq hf hst hc]
  have := isLocallyFiniteMeasure_frameVolume hf
  have h3 : IntegrableOn (fun p : ℝ × N => ∑ i : Fin 3, ‖productForm R j a i.succ p‖ ^ 2)
      (Icc s t ×ˢ univ) (volume.prod (frameVolume f)) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
      fun p hp => (hc p hp.1).continuousWithinAt
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    ← restrict_Ioc_eq_restrict_Icc] at h3
  refine (integral_mono h3 h1 fun p => h.sum_norm_sq_productForm_le a p).trans ?_
  rw [integral_prod _ h1, ← h2]
  exact setIntegral_le_integral hi (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- An increasing function which is `0` at first and `1` at last. -/
private theorem le_one_and_abs_le_one (hρm : Monotone ρ) {t₁ : ℝ} (hρ0 : ∀ t < t₁, ρ t = 0)
    (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) : t₁ ≤ 1 ∧ ∀ t, |ρ t| ≤ 1 := by
  refine ⟨not_lt.1 fun h => one_ne_zero ((hρ1 1 le_rfl).symm.trans (hρ0 1 h)), fun t => ?_⟩
  have h1 : 0 ≤ ρ t := by
    rw [← hρ0 (min t (t₁ - 1)) ((min_le_right _ _).trans_lt (sub_one_lt _))]
    exact hρm (min_le_left _ _)
  rw [abs_of_nonneg h1, ← hρ1 (max t 1) (le_max_right _ _)]
  exact hρm (le_max_left _ _)

/-- The inequalities between the mixed part `η + E`, the second variation `Q` and the equation. -/
private theorem le_of_small {c η E E₁ Q σ t b D D₁ δ : ℝ} (hC : 0 ≤ C)
    (hCc : c * (128 + 32 * C) ≤ 1) (h1 : 3 / 4 * (η + E) ≤ D - b)
    (h2 : -b ≤ (1 + C / 4) * Q + E₁ / 2)
    (h3 : t ≤ 8 * (η + E₁) + 6 * D₁ + 6 * σ) (h4 : Q ≤ c * t) (hσ : 2 * σ ≤ C * Q) (hQ : 0 ≤ Q)
    (hE : E₁ ≤ E) (hη : 0 ≤ η) (hE0 : 0 ≤ E) (ht : 0 ≤ t) (hD : D ≤ δ) (hD₁ : D₁ ≤ δ) :
    E ≤ 9 * δ := by
  have h5 : (1 + C / 4) * Q ≤ t / 128 := by
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + C / 4 by positivity)
    have h7 := mul_le_mul_of_nonneg_right hCc ht
    linarith
  linarith

namespace Perturbation.IsEndTerm

variable (hP : P.IsEndTerm S τ R j ρ) (h : IsProductEnd G f e τ R j) (hτ : Continuous τ)
  (hK : ∀ t, IsCompact {x | τ x ≤ t}) (hP0 : P.support ⊆ {x | 0 < τ x}) (hρ : ContDiff ℝ 1 ρ)
  (hρm : Monotone ρ) {t₁ : ℝ} (ht₁ : 0 < t₁) (hρ0 : ∀ t < t₁, ρ t = 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1)
  (ht : IsTwist e q) (ht' : IsTwist f q) (hS : S.HasGradientBound C) (hC : 0 ≤ C)
  {c : ℝ≥0} (hc : S.HasVariationBound he τ R j c) (hCc : c * (128 + 32 * C) ≤ 1)
  (ha : IsConnection I q a) (hac : ∀ i, HasCompactSupport (a i)) {δ : ℝ}
  (hδ : ∀ T, ∫ x in {x | τ x ≤ T}, ∑ i, ‖selfDual (fun k l => extDeriv he a k l x) i +
    P.deriv 0 a i x‖ ^ 2 ∂frameVolume e ≤ δ)
include hP h hτ hK hP0 hρ hρm ht₁ hρ0 hρ1 ht ht' hS hC hc hCc ha hac hδ

/-- **The mixed part** of the exterior derivative, if the slice term is small. -/
theorem integral_mixed_le {T : ℝ} (hT : 1 ≤ T) (haT : ∀ i x, T ≤ τ x → a i x = 0) :
    ∫ t in (t₁ / 2)..T, ∫ y, ∑ i : Fin 3, ‖extDeriv (isLocalFrameOn_cylinderFrame hf)
      (productForm R j a) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f ≤ 9 * δ := by
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  obtain ⟨ht₁1, hρ01⟩ := le_one_and_abs_le_one hρm hρ0 hρ1
  have h0 : 0 < t₁ / 2 := half_pos ht₁
  have h1 : t₁ / 2 < t₁ := half_lt_self ht₁
  have hsub : Icc (t₁ / 2) T ⊆ Ioi 0 := fun r hr => h0.trans_le hr.1
  have h11 : t₁ / 2 ≤ 1 := h1.le.trans ht₁1
  have e1 := hP.mixed_le h hτ hP0 hρ.continuous h0 h1 hρ0 (h11.trans hT) (hK T) ht ht' ha (he := he)
    hac fun i => closure_minimal (fun x hx => not_lt.1 fun h => hx (haT i x h.le))
      (isClosed_le hτ continuous_const)
  have e2 := hB.neg_integral_mul_le isOpen_Ioi ht' (h11.trans hT) hsub hS hρ hρm (hρ0 _ h1) hρ1
    (by linarith) hT fun i y => Finset.sum_eq_zero fun k _ => by
      rw [haT k _ (h.height (T, y) (one_pos.trans_le hT)).ge, smul_zero]
  have e3 := hP.setIntegral_sum_norm_sq_le h hτ hP0 h0 h1 hρ0 h11 (hK 1) ht ht' ha (he := he) hρ01
  -- the second variation
  have hQ0 : ∀ r, 0 < r → 0 ≤ S.secondVariation fun i y => productForm R j a i.succ (r, y) :=
    fun r hr => hS.integral_inner_deriv_nonneg (isConnection_zero _) S.function_zero
      (hB.isConnection_slice hr)
  have hQi : IntervalIntegrable (fun r => S.secondVariation fun i y =>
      productForm R j a i.succ (r, y)) volume (t₁ / 2) 1 := ContinuousOn.intervalIntegrable
    ((h.continuousOn_secondVariation he ht ht' S ha).mono fun r hr => by
      rw [uIcc_of_le h11] at hr
      exact h0.trans_le hr.1)
  have e5 : 0 ≤ ∫ r in (t₁ / 2)..1, S.secondVariation fun i y => productForm R j a i.succ (r, y) :=
    intervalIntegral.integral_nonneg h11 fun r hr => hQ0 r (h0.trans_le hr.1)
  have hσi : IntervalIntegrable (fun r => ∫ y, ∑ i, ‖S.deriv 0
      (fun i y => productForm R j a i.succ (r, y)) i y‖ ^ 2 ∂frameVolume f) volume (t₁ / 2) 1 :=
    intervalIntegrable_integral hf h11 fun p hp => tendsto_finsetSum Finset.univ fun i _ =>
      Filter.Tendsto.pow (hB.continuousAt_deriv isOpen_Ioi S (h0.trans_le hp.1) i).norm 2
  have hεi : IntervalIntegrable (fun r => ∫ y, ∑ i : Fin 3, ‖extDeriv
      (isLocalFrameOn_cylinderFrame hf) (productForm R j a) 0 i.succ (r, y)‖ ^ 2 ∂frameVolume f)
        volume (t₁ / 2) T :=
    intervalIntegrable_integral hf (h11.trans hT) fun p hp => tendsto_finsetSum Finset.univ
      fun (i : Fin 3) _ => Filter.Tendsto.pow
        (hB.continuousAt_extDeriv hf isOpen_Ioi (h0.trans_le hp.1) 0 i.succ).norm 2
  have e6 := intervalIntegral.integral_mono_on h11 (hσi.const_mul 2)
    (hQi.const_mul C) fun r hr => hS.integral_sq_deriv_le (isConnection_zero _)
      S.function_zero (hB.isConnection_slice (h0.trans_le hr.1))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e6
  have e7 := intervalIntegral.integral_mono_interval le_rfl h11 hT
    (ae_of_all _ fun r => integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _) hεi
  have e8 : 0 ≤ ∫ x in {x | τ x ≤ t₁ / 2}, ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2
      ∂frameVolume e := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have e9 : 0 ≤ ∫ x in {x | τ x ≤ 1}, ∑ i, ∑ k, ‖extDeriv he a i k x‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  exact le_of_small hC hCc e1 e2 e3 (hc.integral_le ha h0.le h11) e6 e5 e7 e8
    (intervalIntegral.integral_nonneg (h11.trans hT) fun r _ =>
      integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _) e9 (hδ T) (hδ 1)

/-- The second variation is small on solutions of the linearised equation. -/
theorem secondVariation_le {T l : ℝ} (hl : 0 < l) (hT : T ∈ Ici (t₁ / 2)) :
    (S.secondVariation fun i y => productForm R j a i.succ (T, y)) ≤
      l * (C ^ 2 / 4 * ∫ x, ∑ i, ‖a i x‖ ^ 2 ∂frameVolume e) + l⁻¹ * (9 * δ) := by
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  have h0 : 0 < t₁ / 2 := half_pos ht₁
  -- a time after the support
  obtain ⟨b, hb⟩ := (isCompact_iUnion hac).bddAbove_image hτ.continuousOn
  have haT : ∀ i x, max (max T 1) (b + 1) ≤ τ x → a i x = 0 := fun i x hx => by
    by_contra h2
    have h3 := hb (mem_image_of_mem τ (mem_iUnion.2 ⟨i, subset_tsupport _ h2⟩))
    linarith [(le_max_right _ (b + 1)).trans hx]
  have hT' : max T 1 ≤ max (max T 1) (b + 1) := le_max_left _ _
  generalize max (max T 1) (b + 1) = T' at haT hT'
  have hsub : Icc (t₁ / 2) T' ⊆ Ioi 0 := fun r hr => h0.trans_le hr.1
  have hTT : t₁ / 2 ≤ T' := hT.trans ((le_max_left _ _).trans hT')
  have e1 := hP.integral_mixed_le h hτ hK hP0 hρ hρm ht₁ hρ0 hρ1 ht ht' hS hC hc hCc ha hac hδ
    ((le_max_right _ _).trans hT') haT
  have e2 := h.integral_sum_norm_sq_le hf he hτ ht ht' ha hac h0 hTT
  have hσi : IntervalIntegrable (fun r => ∫ y, ∑ i, ‖S.deriv 0
      (fun i y => productForm R j a i.succ (r, y)) i y‖ ^ 2 ∂frameVolume f) volume (t₁ / 2) T' :=
    intervalIntegrable_integral hf hTT fun p hp => tendsto_finsetSum Finset.univ fun i _ =>
      Filter.Tendsto.pow (hB.continuousAt_deriv isOpen_Ioi S (hsub hp) i).norm 2
  have hai : IntervalIntegrable (fun r => ∫ y, ∑ i : Fin 3, ‖productForm R j a i.succ (r, y)‖ ^ 2
      ∂frameVolume f) volume (t₁ / 2) T' :=
    intervalIntegrable_integral hf hTT fun p hp => tendsto_finsetSum Finset.univ
      fun (i : Fin 3) _ =>
        Filter.Tendsto.pow (hB.contMDiffAt i.succ p (hsub hp)).continuousAt.norm 2
  have e3 := intervalIntegral.integral_mono_on hTT hσi (hai.const_mul (C ^ 2 / 4)) fun r hr =>
    hS.integral_sq_deriv_zero_le (hB.isConnection_slice (hsub hr))
  rw [intervalIntegral.integral_const_mul] at e3
  have e4 := hB.secondVariation_sub_le isOpen_Ioi ht' hTT hsub S
    (hS.toFun_eq_zero (isConnection_zero _) S.function_zero)
    (r := T) (r' := T') ⟨hT, (le_max_left _ _).trans hT'⟩ (right_mem_Icc.2 hTT) hl
  have e5 : (S.secondVariation fun i y => productForm R j a i.succ (T', y)) = 0 := by
    have h1 : ∀ (i : Fin 3) y, productForm R j a i.succ (T', y) = 0 := fun i y =>
      Finset.sum_eq_zero fun k _ => by
        rw [haT k _ (h.height (T', y) (h0.trans_le hTT)).ge, smul_zero]
    simp [SliceTerm.secondVariation, h1]
  rw [e5, sub_zero] at e4
  refine e4.trans (add_le_add (mul_le_mul_of_nonneg_left (e3.trans
    (mul_le_mul_of_nonneg_left e2 (by positivity))) hl.le)
      (mul_le_mul_of_nonneg_left e1 (inv_nonneg.2 hl.le)))

/-- **The slice term** is small on solutions of the linearised equation. -/
theorem setIntegral_sum_norm_deriv_le {T l : ℝ} (hT : 1 ≤ T) (hl : 0 < l) :
    ∫ x in {x | τ x ≤ T}, ∑ i, ‖P.deriv 0 a i x‖ ^ 2 ∂frameVolume e ≤
      C / 2 * (T * (l * (C ^ 2 / 4 * ∫ x, ∑ i, ‖a i x‖ ^ 2 ∂frameVolume e) + l⁻¹ * (9 * δ))) := by
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  obtain ⟨ht₁1, hρ01⟩ := le_one_and_abs_le_one hρm hρ0 hρ1
  have h0 : 0 < t₁ / 2 := half_pos ht₁
  have h1 : t₁ / 2 < t₁ := half_lt_self ht₁
  have hTT : t₁ / 2 ≤ T := (h1.le.trans ht₁1).trans hT
  have e1 := hP.setIntegral_sum_norm_deriv_sq_le h hτ hP0 h0 h1 hρ0 hTT (hK T) ht ht' ha he hρ01
  have e2 := fun r (hr : t₁ / 2 ≤ r) =>
    hP.secondVariation_le h hτ hK hP0 hρ hρm ht₁ hρ0 hρ1 ht ht' hS hC hc hCc ha hac hδ hl hr
  set B := l * (C ^ 2 / 4 * ∫ x, ∑ i, ‖a i x‖ ^ 2 ∂frameVolume e) + l⁻¹ * (9 * δ)
  have hσi : IntervalIntegrable (fun r => ∫ y, ∑ i, ‖S.deriv 0
      (fun i y => productForm R j a i.succ (r, y)) i y‖ ^ 2 ∂frameVolume f) volume (t₁ / 2) T :=
    intervalIntegrable_integral hf hTT fun p hp => tendsto_finsetSum Finset.univ fun i _ =>
      Filter.Tendsto.pow (hB.continuousAt_deriv isOpen_Ioi S (h0.trans_le hp.1) i).norm 2
  have e3 := intervalIntegral.integral_mono_on hTT hσi
    (intervalIntegrable_const (c := C / 2 * B)) fun r hr => by
      have h3 := hS.integral_sq_deriv_le (isConnection_zero _) S.function_zero
        (hB.isConnection_slice (h0.trans_le hr.1))
      have h4 := mul_le_mul_of_nonneg_left (e2 r hr.1) hC
      rw [SliceTerm.secondVariation] at h4
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at e3
  have hB0 : 0 ≤ B := (hS.integral_inner_deriv_nonneg (isConnection_zero _) S.function_zero
    (hB.isConnection_slice (h0.trans_le hTT))).trans (e2 T hTT)
  refine (e1.trans e3).trans ((mul_le_mul_of_nonneg_right (sub_le_self T h0.le)
    (by positivity)).trans_eq (by ring))

end Perturbation.IsEndTerm

end FurtherProofs.PropertyP
