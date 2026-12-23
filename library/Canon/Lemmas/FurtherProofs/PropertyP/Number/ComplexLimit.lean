/-
Limits of complex gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.WeakAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation

/-!
# Limits of complex gauge transformations

Complex gauge transformations from a fixed connection to the connections `A + w k` converge
uniformly, and the forms `w k` converge in `L²` to a smooth form `v`.  The limit satisfies the
equation of complex gauge transformations from `A` to `A + v` in the weak sense.  This is a linear
equation of Dirac type with smooth coefficients, so the limit is smooth.

## Main definitions

* `FurtherProofs.PropertyP.complexForm s p t`: the complex function `p + t √-1` as a pair of a
  function and a self-dual two-form.
* `FurtherProofs.PropertyP.contractForm v`: the contraction of forms with `v`.

## Main results

* `FurtherProofs.PropertyP.integral_inner_eq_of_tendsto`: the weak equation passes to limits.
* `FurtherProofs.PropertyP.contMDiff_complexForm_of_integral_eq`: regularity.
* `FurtherProofs.PropertyP.exists_isComplexGauge_of_seq`: limits of complex gauge transformations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]} {s p t : M → ℍ[ℝ]}

/-- A function with values in the complex quaternions as a pair of a function and a self-dual
two-form. -/
def complexForm (s p t : M → ℍ[ℝ]) (x : M) : FormSpace :=
  functionForm (p x) + formLeft (s x) (functionForm (t x))

omit [IsManifold I ∞ M] in
theorem contMDiff_complexForm (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (ht : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (complexForm s p t) :=
  (functionForm.contDiff.comp_contMDiff hp).add
    ((isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply
      (functionForm.contDiff.comp_contMDiff ht))

/-- **The formal adjoint on complex functions.** -/
theorem deformationAdjointAt_complexForm (hA : ∀ i x, (A i x).re = 0)
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h0 : ∀ x, leftCommutator he s x = 0) (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (ht : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t) (x : M) :
    deformationAdjointAt he A (complexForm s p t) x =
      -(covForm e A p x + formLeft (s x) (covForm e A t x)) := by
  have hp' : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => functionForm (p x) :=
    functionForm.contDiff.comp_contMDiff hp
  have ht' : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => functionForm (t x) :=
    functionForm.contDiff.comp_contMDiff ht
  have hst : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => formLeft (s x) (functionForm (t x)) :=
    (isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply ht'
  have h1 : deformationAdjointAt he A (complexForm s p t) x =
      deformationAdjointAt he A (fun x => functionForm (p x)) x +
        deformationAdjointAt he A (fun x => formLeft (s x) (functionForm (t x))) x := by
    have h2 : ∀ k, frameDeriv e k (complexForm s p t) x =
        frameDeriv e k (fun x => functionForm (p x)) x +
          frameDeriv e k (fun x => formLeft (s x) (functionForm (t x))) x := fun k =>
      frameDeriv_fun_add e k (hp'.mdifferentiableAt (by simp)) (hst.mdifferentiableAt (by simp))
    simp only [deformationAdjointAt, h2, map_add, complexForm, neg_add, Finset.sum_add_distrib]
    abel
  rw [h1, deformationAdjointAt_formLeft hs hs2 h0 ht' x, neg_add]
  refine congrArg₂ _ (deformationAdjointAt_cons hA hp x) ?_
  rw [← map_neg]
  exact congrArg _ (deformationAdjointAt_cons hA ht x)

section Contract

/-- The contraction of two forms as a function. -/
def contractForm (v : FormSpace) : FormSpace →L[ℝ] FormSpace :=
  ∑ i, functionForm.comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (v i)).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i))

theorem contractForm_apply (v a : FormSpace) :
    contractForm v a = functionForm (∑ i, v i * a i) := by
  simp [contractForm]

theorem inner_functionForm_left (c : ℍ[ℝ]) (a : FormSpace) : ⟪functionForm c, a⟫ = ⟪c, a 0⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp

theorem formLeft_functionForm_apply_zero {s : ℍ[ℝ]} (hs : s.re = 0) (c : ℍ[ℝ]) :
    formLeft s (functionForm c) 0 = 0 := by
  have h7 : ∀ i : Fin 3, functionForm c i.succ = 0 := fun i => rfl
  have h8 : functionForm c 1 = 0 := h7 0
  have h9 : functionForm c 2 = 0 := h7 1
  have h10 : functionForm c 3 = 0 := h7 2
  simp [formLeft, hs, h8, h9, h10]

/-- The adjoint of the multiplication by complex quaternions. -/
theorem inner_complexRight {s : ℍ[ℝ]} (hs : s * s = -1) {v : FormSpace} (hv : ∀ i, (v i).re = 0)
    (p t : ℍ[ℝ]) (a : FormSpace) : ⟪a, complexRight s p t v⟫ =
      -⟪contractForm v a - formLeft s (contractForm v (formLeft s a)),
        functionForm p + formLeft s (functionForm t)⟫ := by
  have hs0 := re_eq_zero_of_mul_self hs
  have h1 : ∀ (q : ℍ[ℝ]) (b : FormSpace),
      ⟪b, valueRight q v⟫ = -⟪∑ i, v i * b i, q⟫ := fun q b => by
    rw [PiLp.inner_apply, sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : star (v i) = -v i := by
      ext <;> simp [hv]
    rw [valueRight_apply, Quaternion.inner_def, Quaternion.inner_def, star_mul, h2, mul_neg,
      mul_neg, Quaternion.re_neg, ← mul_assoc, re_mul_comm, mul_assoc]
  rw [complexRight_apply, inner_add_right, h1, ← neg_neg ⟪a, formLeft s _⟫,
    ← inner_formLeft_left hs0, h1, inner_sub_left, inner_formLeft_left hs0, contractForm_apply,
    contractForm_apply, inner_functionForm_left, inner_functionForm_left, map_add,
    formLeft_formLeft, hs, formLeft_neg_one, PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply,
    formLeft_functionForm_apply_zero hs0, formLeft_functionForm_apply_zero hs0, zero_add, add_zero,
    functionForm_apply_zero, functionForm_apply_zero, inner_neg_right]
  ring

/-- The multiplication by complex quaternions is continuous. -/
theorem continuous_complexRight {X : Type*} [TopologicalSpace X] {r f g : X → ℍ[ℝ]}
    {w : X → FormSpace} (hr : Continuous r) (hf : Continuous f) (hg : Continuous g)
    (hw : Continuous w) : Continuous fun x => complexRight (r x) (f x) (g x) (w x) := by
  have h1 : ∀ {f : X → ℍ[ℝ]}, Continuous f → Continuous fun x => valueRight (f x) (w x) := fun hf =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ((PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin 4 => ℍ[ℝ]) i).continuous.comp hw).mul hf)
  exact (h1 hf).add ((isBoundedLinearMap_formLeft.continuous.comp hr).clm_apply (h1 hg))

theorem tendsto_complexRight {ι : Type*} {l : Filter ι} {f g : ι → ℍ[ℝ]} {a b : ℍ[ℝ]}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (s : ℍ[ℝ]) (v : FormSpace) :
    Tendsto (fun k => complexRight s (f k) (g k) v) l (𝓝 (complexRight s a b v)) := by
  simpa only [Function.comp_def] using ((continuous_complexRight continuous_const continuous_fst
    continuous_snd continuous_const).tendsto (a, b)).comp (hf.prodMk_nhds hg)

/-- Uniform limits. -/
private theorem exists_tendsto {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℍ[ℝ]}
    (hf : ∀ k, Continuous (f k)) (h : ∀ k x, ‖f (k + 1) x - f k x‖ ≤ (1 / 2) ^ k) :
    ∃ g : X → ℍ[ℝ], Continuous g ∧ ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x)) := by
  refine ⟨fun x => f 0 x + ∑' k, (f (k + 1) x - f k x), (hf 0).add (continuous_tsum
    (fun k => (hf (k + 1)).sub (hf k)) summable_geometric_two h), fun x => ?_⟩
  simpa only [Finset.sum_range_sub fun k => f k x, add_sub_cancel] using (Summable.of_norm_bounded
    summable_geometric_two fun k => h k x).hasSum.tendsto_sum_nat.const_add (f 0 x)

end Contract

omit [IsManifold I ∞ M] in
/-- The parts of a smooth complex function are smooth. -/
theorem contMDiff_of_complexForm (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (complexForm s p t)) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p ∧ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t := by
  have hs0 := fun x => re_eq_zero_of_mul_self (hs2 x)
  have h0 : ∀ {f : M → FormSpace}, ContMDiff I 𝓘(ℝ, FormSpace) ∞ f →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => f x 0 := fun hf =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hf
  have h1 : p = fun x => complexForm s p t x 0 := funext fun x => by
    rw [complexForm, PiLp.add_apply, formLeft_functionForm_apply_zero (hs0 x), add_zero,
      functionForm_apply_zero]
  have h2 : t = fun x => -formLeft (s x) (complexForm s p t x) 0 := funext fun x => by
    rw [complexForm, map_add, PiLp.add_apply, formLeft_functionForm_apply_zero (hs0 x), zero_add,
      formLeft_formLeft, hs2, formLeft_neg_one, PiLp.neg_apply, functionForm_apply_zero, neg_neg]
  refine ⟨h1 ▸ h0 h, ?_⟩
  rw [h2]
  exact (h0 ((isBoundedLinearMap_formLeft.contDiff.comp_contMDiff hs).clm_apply h)).neg

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The weak equation** of complex gauge transformations. -/
theorem IsComplexGauge.integral_inner_eq {w ψ : M → FormSpace}
    (h : IsComplexGauge e s (A + components w) A p t) (hA : ∀ i, Continuous (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h0 : ∀ x, leftCommutator he s x = 0) (hψ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, ⟪deformationAt he A ψ x, complexForm s p t x⟫ ∂frameVolume e =
      ∫ x, ⟪ψ x, complexRight (s x) (p x) (t x) (w x)⟫ ∂frameVolume e := by
  rw [← integral_inner_deformationAdjointAt hA hψ hc
    (contMDiff_complexForm hs h.contMDiff_left h.contMDiff_right)]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg (fun a => ⟪ψ x, a⟫) ?_)
  have h1 := h.homDeriv_eq x
  rw [toForm_homDeriv_add, toForm_homDeriv_add, map_add, add_add_add_comm] at h1
  rw [deformationAdjointAt_complexForm hA0 hs hs2 h0 h.contMDiff_left h.contMDiff_right,
    eq_neg_of_add_eq_zero_left h1, neg_neg, complexRight_apply]

section Limit

variable {μ : Measure M} [IsLocallyFiniteMeasure μ] {p t : ℕ → M → ℍ[ℝ]} {p' t' : M → ℍ[ℝ]} {R : ℝ}
  (hs : Continuous s) (hs2 : ∀ x, s x * s x = -1) (hpc : ∀ k, Continuous (p k))
  (htc : ∀ k, Continuous (t k)) (hpR : ∀ k x, ‖p k x‖ ≤ R) (htR : ∀ k x, ‖t k x‖ ≤ R)
  (hp : ∀ x, Tendsto (fun k => p k x) atTop (𝓝 (p' x)))
  (ht : ∀ x, Tendsto (fun k => t k x) atTop (𝓝 (t' x))) {ψ : M → FormSpace} (hψ : Continuous ψ)
  (hc : HasCompactSupport ψ)
include hs hs2 hpc htc hpR htR hp ht hψ hc

omit [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
/-- Limits of the pairings with complex functions. -/
theorem tendsto_integral_inner_complexForm :
    Tendsto (fun k => ∫ x, ⟪ψ x, complexForm s (p k) (t k) x⟫ ∂μ) atTop
      (𝓝 (∫ x, ⟪ψ x, complexForm s p' t' x⟫ ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖ * (R + R))
    (fun k => (hψ.inner ((functionForm.continuous.comp (hpc k)).add
      ((isBoundedLinearMap_formLeft.continuous.comp hs).clm_apply
        (functionForm.continuous.comp (htc k))))).aestronglyMeasurable)
    ((hψ.integrable_of_hasCompactSupport hc).norm.mul_const _)
    (fun k => ae_of_all _ fun x => (norm_inner_le_norm _ _).trans ?_)
    (ae_of_all _ fun x => tendsto_const_nhds.inner
      (((functionForm.continuous.tendsto _).comp (hp x)).add
        (((formLeft (s x)).continuous.tendsto _).comp
          ((functionForm.continuous.tendsto _).comp (ht x)))))
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · rw [norm_functionForm]
    exact hpR k x
  · rw [norm_formLeft, norm_eq_one_of_mul_self (hs2 x), one_mul, norm_functionForm]
    exact htR k x

omit [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
/-- Limits of the pairings with products. -/
theorem tendsto_integral_inner_complexRight {w : ℕ → M → FormSpace} {v : M → FormSpace}
    (hw : ∀ k, Continuous (w k)) (hv : Continuous v)
    (hwv : Tendsto (fun k => eLpNorm (w k - v) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ⟪ψ x, complexRight (s x) (p k x) (t k x) (w k x)⟫ ∂μ) atTop
      (𝓝 (∫ x, ⟪ψ x, complexRight (s x) (p' x) (t' x) (v x)⟫ ∂μ)) := by
  have hint : ∀ k {a : M → FormSpace}, Continuous a →
      Integrable (fun x => ⟪ψ x, complexRight (s x) (p k x) (t k x) (a x)⟫) μ := fun k a ha =>
    (hψ.inner (continuous_complexRight hs (hpc k) (htc k) ha)).integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left]))
  have hbound : ∀ k x a, ‖⟪ψ x, complexRight (s x) (p k x) (t k x) a⟫‖ ≤
      (R + R) * (‖ψ x‖ * ‖a‖) := fun k x a => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((norm_complexRight_le (hs2 x) _ _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (add_le_add (hpR k x) (htR k x)) (norm_nonneg _)
  have hR1 : Tendsto (fun k => ∫ x, ⟪ψ x, complexRight (s x) (p k x) (t k x) (v x)⟫ ∂μ) atTop
      (𝓝 (∫ x, ⟪ψ x, complexRight (s x) (p' x) (t' x) (v x)⟫ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => (R + R) * (‖ψ x‖ * ‖v x‖))
      (fun k => (hint k hv).aestronglyMeasurable)
      (((hψ.norm.mul hv.norm).integrable_of_hasCompactSupport
        (hc.mono fun x hx h0 => hx (by simp [h0]))).const_mul _)
      (fun k => ae_of_all _ fun x => hbound k x _)
      (ae_of_all _ fun x => tendsto_const_nhds.inner (tendsto_complexRight (hp x) (ht x) _ _))
  have hR2 : Tendsto (fun k => ∫ x, ⟪ψ x, complexRight (s x) (p k x) (t k x) ((w k - v) x)⟫ ∂μ)
      atTop (𝓝 0) := by
    have h1 := tendsto_integral_of_L1' (μ := μ) (l := atTop) (fun _ : M => (0 : ℝ))
      aestronglyMeasurable_const (Eventually.of_forall fun k => hint k ((hw k).sub hv)) ?_
    · rwa [integral_zero] at h1
    have h2 : Tendsto (fun k => ENNReal.ofReal (R + R) * (eLpNorm ψ 2 μ * eLpNorm (w k - v) 2 μ))
        atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (R + R)) (ENNReal.Tendsto.const_mul
        hwv (Or.inr (hψ.memLp_of_hasCompactSupport (p := 2) (μ := μ) hc).eLpNorm_ne_top))
          (Or.inr ENNReal.ofReal_ne_top)
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun k => zero_le)
      fun k => ?_
    have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) (r := 1)
      (μ := μ) (f := ψ) (g := w k - v) hψ.aestronglyMeasurable
      ((hw k).sub hv).aestronglyMeasurable (fun a b => ‖a‖ * ‖b‖) 1 (ae_of_all _ fun x => by simp)
    rw [ENNReal.coe_one, one_mul] at h3
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 1).trans
      (mul_le_mul_right h3 _)
    simpa using hbound k x ((w k - v) x)
  have h1 := hR2.add hR1
  rw [zero_add] at h1
  refine h1.congr fun k => ?_
  rw [← integral_add (hint k ((hw k).sub hv)) (hint k hv)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← inner_add_right, ← map_add, Pi.sub_apply, sub_add_cancel]

end Limit

/-- **The weak equation passes to limits.** -/
theorem integral_inner_eq_of_tendsto {w : ℕ → M → FormSpace} {v ψ : M → FormSpace}
    {p t : ℕ → M → ℍ[ℝ]} {p' t' : M → ℍ[ℝ]} {R : ℝ}
    (h : ∀ k, IsComplexGauge e s (A + components (w k)) A (p k) (t k)) (hA : ∀ i, Continuous (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h0 : ∀ x, leftCommutator he s x = 0) (hR : ∀ k x, ‖p k x‖ ≤ R)
    (hp : ∀ x, Tendsto (fun k => p k x) atTop (𝓝 (p' x)))
    (ht : ∀ x, Tendsto (fun k => t k x) atTop (𝓝 (t' x))) (hw : ∀ k, Continuous (w k))
    (hv : Continuous v) (hwv : Tendsto (fun k => eLpNorm (w k - v) 2 (frameVolume e)) atTop (𝓝 0))
    (hψ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, ⟪deformationAt he A ψ x, complexForm s p' t' x⟫ ∂frameVolume e =
      ∫ x, ⟪ψ x, complexRight (s x) (p' x) (t' x) (v x)⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hDc : HasCompactSupport (deformationAt he A ψ) :=
    hc.mono' fun x hx => by_contra fun hx' => hx (by
      simp [deformationAt, frameDeriv_eq_zero_of_notMem_tsupport _ _ hx',
        image_eq_zero_of_notMem_tsupport hx'])
  have htR : ∀ k x, ‖t k x‖ ≤ R := fun k x => ((h k).norm_right_le x).trans (hR k x)
  have hpc := fun k => (h k).contMDiff_left.continuous
  have htc := fun k => (h k).contMDiff_right.continuous
  refine tendsto_nhds_unique (tendsto_integral_inner_complexForm hs.continuous hs2 hpc htc hR htR hp
    ht (continuous_deformationAt hA hψ).1 hDc) ?_
  refine (tendsto_integral_inner_complexRight hs.continuous hs2 hpc htc hR htR hp ht hψ.continuous
    hc hw hv hwv).congr fun k => ?_
  exact ((h k).integral_inner_eq hA hA0 hs hs2 h0 hψ hc).symm

section Weak

variable {v : M → FormSpace} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
  (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v)
  (h : ∀ ψ : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ ψ → HasCompactSupport ψ →
    ∫ x, ⟪deformationAt he A ψ x, complexForm s p t x⟫ ∂frameVolume e =
      ∫ x, ⟪ψ x, complexRight (s x) (p x) (t x) (v x)⟫ ∂frameVolume e)
include hA hs hv h

/-- **Regularity of weak complex gauge transformations.** -/
theorem contMDiff_complexForm_of_integral_eq (hs2 : ∀ x, s x * s x = -1)
    (hv0 : ∀ x i, (v x i).re = 0) (hp : Continuous p) (ht : Continuous t) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (complexForm s p t) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hL : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ fun x => formLeft (s x) :=
    (isBoundedLinearMap_formLeft.contDiff : ContDiff ℝ ∞ formLeft).comp_contMDiff hs
  have hU : Continuous (complexForm s p t) := (functionForm.continuous.comp hp).add
    (hL.continuous.clm_apply (functionForm.continuous.comp ht))
  have hcv : Continuous fun x => complexRight (s x) (p x) (t x) (v x) :=
    continuous_complexRight hs.continuous hp ht hv.continuous
  have hS : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ fun x => contractForm (v x) :=
    ContMDiff.sum fun i _ => contMDiff_const.clm_comp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contMDiff ((PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff hv)).clm_comp contMDiff_const)
  refine IsDiracSymbol.contMDiff_of_integral_eq_zero he isDiracSymbol_deformationSymbol
    (B := fun x => deformationPotential he A x + (contractForm (v x) -
      (formLeft (s x)).comp ((contractForm (v x)).comp (formLeft (s x)))))
    ((contMDiff_deformationPotential he hA).add (hS.sub (hL.clm_comp (hS.clm_comp hL)))) hU
    fun ψ hψ hc => ?_
  have h2 : ∀ x, ⟪complexForm s p t x, ∑ i, deformationSymbol i (frameDeriv e i ψ x) +
      (deformationPotential he A x + (contractForm (v x) -
        (formLeft (s x)).comp ((contractForm (v x)).comp (formLeft (s x))))) (ψ x)⟫ =
      ⟪deformationAt he A ψ x, complexForm s p t x⟫ -
        ⟪ψ x, complexRight (s x) (p x) (t x) (v x)⟫ := fun x => by
    rw [inner_complexRight (hs2 x) (hv0 x), sub_neg_eq_add, real_inner_comm, add_apply, ← add_assoc,
      inner_add_left]
    rfl
  simp only [h2]
  have hD := (continuous_deformationAt (he := he) (fun i => (hA i).continuous) hψ).1
  rw [integral_sub ((hD.inner hU).integrable_of_hasCompactSupport (hc.mono' fun x hx =>
      by_contra fun hx' => hx (by simp [deformationAt, image_eq_zero_of_notMem_tsupport hx',
        frameDeriv_eq_zero_of_notMem_tsupport _ _ hx'])))
    ((hψ.continuous.inner hcv).integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left]))), h ψ hψ hc, sub_self]

/-- **The equation of weak complex gauge transformations.** -/
theorem deformationAdjointAt_eq_of_integral_eq (hp : Continuous p) (ht : Continuous t)
    (hU : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (complexForm s p t)) (x : M) :
    deformationAdjointAt he A (complexForm s p t) x = complexRight (s x) (p x) (t x) (v x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hD := (continuous_deformationAt (he := he) (fun i => (hA i).continuous) hU).2
  have hcv := continuous_complexRight hs.continuous hp ht hv.continuous
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  suffices h1 : ∀ c : FormSpace, (fun y => ⟪c, deformationAdjointAt he A (complexForm s p t) y -
      complexRight (s y) (p y) (t y) (v y)⟫) = 0 from congrFun (h1 _) x
  intro c
  have hF : Continuous fun y => ⟪c, deformationAdjointAt he A (complexForm s p t) y -
      complexRight (s y) (p y) (t y) (v y)⟫ := continuous_const.inner (hD.sub hcv)
  refine (Continuous.ae_eq_iff_eq (frameVolume e) hF continuous_zero).1
    (ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hF.locallyIntegrable fun g hg hgc => ?_)
  have hψ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun y => g y • c := hg.smul contMDiff_const
  have hψc : HasCompactSupport fun y => g y • c := hgc.smul_right
  have h2 := h _ hψ hψc
  rw [← integral_inner_deformationAdjointAt (fun i => (hA i).continuous) hψ hψc hU, ← sub_eq_zero,
    ← integral_sub ((hψ.continuous.inner hD).integrable_of_hasCompactSupport
      (hψc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left])))
    ((hψ.continuous.inner hcv).integrable_of_hasCompactSupport
      (hψc.mono fun x hx h0 => hx (by simp only [h0, inner_zero_left])))] at h2
  rw [← h2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, inner_sub_right, real_inner_smul_left, mul_sub]

end Weak

/-- **Limits of complex gauge transformations** are complex gauge transformations. -/
theorem exists_isComplexGauge_of_seq {w : ℕ → M → FormSpace} {v : M → FormSpace}
    {p t : ℕ → M → ℍ[ℝ]} {R : ℝ} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h0 : ∀ x, leftCommutator he s x = 0)
    (h : ∀ k, IsComplexGauge e s (A + components (w k)) A (p k) (t k)) (hR : ∀ k x, ‖p k x‖ ≤ R)
    (hp : ∀ k x, ‖p (k + 1) x - p k x‖ ≤ (1 / 2) ^ k)
    (ht : ∀ k x, ‖t (k + 1) x - t k x‖ ≤ (1 / 2) ^ k)
    (hw : ∀ k, Continuous (w k)) (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v)
    (hv0 : ∀ x i, (v x i).re = 0)
    (hwv : Tendsto (fun k => eLpNorm (w k - v) 2 (frameVolume e)) atTop (𝓝 0)) :
    ∃ p' t', IsComplexGauge e s (A + components v) A p' t' ∧
      (∀ x, Tendsto (fun k => p k x) atTop (𝓝 (p' x))) ∧
      ∀ x, Tendsto (fun k => t k x) atTop (𝓝 (t' x)) := by
  obtain ⟨p', hpc, hp⟩ := exists_tendsto (fun k => (h k).contMDiff_left.continuous) hp
  obtain ⟨t', htc, ht⟩ := exists_tendsto (fun k => (h k).contMDiff_right.continuous) ht
  refine ⟨p', t', ?_, hp, ht⟩
  have h1 := fun ψ (hψ : ContMDiff I 𝓘(ℝ, FormSpace) ∞ ψ) (hc : HasCompactSupport ψ) =>
    integral_inner_eq_of_tendsto h (fun i => (hA i).continuous) hA0 hs hs2 h0 hR hp ht hw
      hv.continuous hwv hψ hc
  have hU := contMDiff_complexForm_of_integral_eq hA hs hv h1 hs2 hv0 hpc htc
  obtain ⟨hp', ht'⟩ := contMDiff_of_complexForm hs hs2 hU
  refine ⟨hp', ht', fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact tendsto_nhds_unique ((hp x).norm.pow 2)
      ((((ht x).norm.pow 2).const_add 1).congr fun k => ((h k).norm_sq_eq x).symm)
  · exact tendsto_nhds_unique ((hp x).inner (ht x))
      (tendsto_const_nhds.congr fun k => ((h k).inner_eq_zero x).symm)
  · have h3 := deformationAdjointAt_eq_of_integral_eq hA hs hv h1 hpc htc hU x
    rw [deformationAdjointAt_complexForm hA0 hs hs2 h0 hp' ht', complexRight_apply,
      neg_eq_iff_add_eq_zero] at h3
    rw [toForm_homDeriv_add, toForm_homDeriv_add, map_add, add_add_add_comm, h3]

end FurtherProofs.PropertyP
