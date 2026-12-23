/-
Solutions with a small term on a product end have little energy on each slab.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.SlabChange
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Size
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CloseTerms
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.SlabEnergy

/-!
# Little energy on each slab

On a product end let a perturbation be close to a small slice term.  Then the solutions of charge
zero have little energy on each slab of fixed width.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.norm_selfDualForm_le`: the perturbation.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.setLIntegral_energyDensity_le`: the energy.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q}
  {P₀ P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {ρ : ℝ → ℝ} {θ : ℝ≥0}

omit [BoundarylessManifold J N] [T2Space N] [CompactSpace N] in
/-- The values of a perturbation which is close to a small slice term. -/
theorem Perturbation.IsEndTerm.norm_selfDualForm_le (hP₀ : P₀.IsEndTerm S τ R j ρ)
    (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hρ01 : ∀ t, ρ t ∈ Icc 0 1) (hS : S.HasSize θ)
    (hs₀ : P₀.support ⊆ {x | 0 < τ x}) (hPP : P.IsClose P₀ θ) (hA : IsConnection I q A) (x : M) :
    ‖selfDualForm (P.toFun A) x‖ ≤ 2 * θ := by
  have h1 := enorm_add_le (selfDualForm (P.toFun A - P₀.toFun A) x) (selfDualForm (P₀.toFun A) x)
  rw [← selfDualForm_add, sub_add_cancel] at h1
  have h2 := h1.trans (add_le_add (hPP.enorm_le x hA)
    (hP₀.enorm_selfDualForm_le h he ht ht' hs₀ hρ01 hS hA x))
  rw [← ofReal_norm, ← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at h2
  push_cast at h2
  linarith

/-- **The energy of solutions of charge zero on slabs**, if the perturbation is close to a small
slice term. -/
theorem Perturbation.IsEndTerm.setLIntegral_energyDensity_le (hP₀ : P₀.IsEndTerm S τ R j ρ)
    (h : IsProductEnd G f e τ R j) (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Measurable τ)
    (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ) (hρ01 : ∀ t, ρ t ∈ Icc 0 1) (hS : S.HasSize θ)
    (hs₀ : P₀.support ⊆ {x | 0 < τ x}) (hPP : P.IsClose P₀ θ) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hs : P.support ⊆ {x | t₁ < τ x}) (hA : IsSolution he P A) (hc : charge he A = 0) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) : ∫⁻ x in {x | |τ x - t| < r}, ENNReal.ofReal (energyDensity he A x)
      ∂frameVolume e ≤ ENNReal.ofReal (8 * θ + 8 * θ ^ 2 * r * (frameVolume f univ).toReal +
        θ ^ 2 / 2) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hc (P : Perturbation (I := I) e q) i : Continuous (P.toFun A i) :=
    (P.contMDiff i hA.isConnection).continuous
  have h0 : MemLp (selfDualForm (P.toFun A - P₀.toFun A)) 2 (frameVolume e) :=
    ⟨(continuous_selfDualForm fun i => (hc P i).sub (hc P₀ i)).aestronglyMeasurable,
      (hPP.eLpNorm_le hA.isConnection).trans_lt ENNReal.coe_lt_top⟩
  have h1 := hP₀.setIntegral_energyDensity_le h ht ht' hτ hρ hρm hρ01
    (fun A hA => hS.abs_function_le hA) hA ht₁ (fun i x hx => P.eq_zero i fun h => (hs h).not_ge hx)
    h0 (a := t - r) (b := t + r) (by linarith)
  have h2 : ∫ x, ‖selfDualForm (P.toFun A - P₀.toFun A) x‖ ^ 2 ∂frameVolume e ≤ θ ^ 2 := by
    have h2 := hPP.eLpNorm_le hA.isConnection
    rw [h0.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff θ.coe_nonneg] at h2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at h2
    exact (Real.sqrt_le_left θ.coe_nonneg).1 h2
  have h3 : ∫ x in τ ⁻¹' Ioc (t - r) (t + r), ‖selfDualForm (P.toFun A) x‖ ^ 2 ∂frameVolume e ≤
      8 * θ ^ 2 * r * (frameVolume f univ).toReal := by
    set V := Ioc (t - r) (t + r) ∩ Ioi 0
    have hV : frameVolume e (τ ⁻¹' V) ≤ ENNReal.ofReal (2 * r) * frameVolume f univ := by
      rw [h.isProductPart.frameVolume_preimage hf he hτ (measurableSet_Ioc.inter measurableSet_Ioi)
        inter_subset_right]
      refine mul_le_mul_left ((measure_mono inter_subset_left).trans_eq ?_) _
      rw [Real.volume_Ioc]
      congr 1
      ring
    have hVt : ENNReal.ofReal (2 * r) * frameVolume f univ ≠ ⊤ := by finiteness
    have h4 := hP₀.norm_selfDualForm_le h he ht ht' hρ01 hS hs₀ hPP hA.isConnection
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hτ measurableSet_Ioc)
      (preimage_mono (inter_subset_left : V ⊆ _)) fun x hx => ?_]
    · refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
        (hV.trans_lt hVt.lt_top) (C := 4 * θ ^ 2) fun x _ => ?_).trans ?_)
      · rw [norm_pow, norm_norm]
        nlinarith [h4 x, norm_nonneg (selfDualForm (P.toFun A) x)]
      · have h5 := ENNReal.toReal_mono hVt hV
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
        refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
        ring
    · have h5 : ∀ i, P.toFun A i x = 0 := fun i => P.eq_zero i fun h5 =>
        hx.2 ⟨hx.1, ht₁.trans (hs h5)⟩
      have h6 := PropertyP.enorm_selfDualForm_le (P.toFun A) x
      simp only [formSize, h5, enorm_zero, Finset.sum_const_zero, nonpos_iff_eq_zero,
        enorm_eq_zero] at h6
      simp [h6]
  calc ∫⁻ x in {x | |τ x - t| < r}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e
      ≤ ∫⁻ x in τ ⁻¹' Ioc (t - r) (t + r), ENNReal.ofReal (energyDensity he A x)
          ∂frameVolume e := lintegral_mono_set fun x hx => by
        have h4 := abs_lt.1 (show |τ x - t| < r from hx)
        exact ⟨by linarith, by linarith⟩
    _ = ENNReal.ofReal (∫ x in τ ⁻¹' Ioc (t - r) (t + r), energyDensity he A x ∂frameVolume e) :=
        (ofReal_integral_eq_lintegral_ofReal hA.integrable.integrableOn
          (ae_of_all _ fun x => energyDensity_nonneg he A x)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [‹charge he A = 0›] at h1
      linarith)

end FurtherProofs.PropertyP
