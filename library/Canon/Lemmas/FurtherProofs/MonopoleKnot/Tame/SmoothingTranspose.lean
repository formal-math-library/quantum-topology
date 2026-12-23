/-
Transposes of smoothing operators and the products they allow in square mean.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalTranspose
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Scales

/-!
# Transposes of smoothing operators

The transpose of a smoothing operator for the volume of the frame is a sum of smoothing operators.
By duality a smoothing operator is bounded on products of a function with a value of another one.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothing.exists_transpose`: the transpose.
* `FurtherProofs.MonopoleKnot.IsSmoothing.exists_lintegral_mul_le`: products.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.IsSmoothing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {A : (Y → W) → Y → ℝ}

/-- A smoothing operator applied after a linear map. -/
theorem comp_clm (hA : IsSmoothing e A) (L : W' →L[ℝ] W) :
    IsSmoothing e fun u : Y → W' => A fun y => L (u y) := by
  induction hA with
  | average hζ hη hκ R l => exact average hζ hη hκ R (l.comp L)
  | mean hζ hν l => exact mean hζ hν (l.comp L)
  | zero => exact zero
  | add hA hB ihA ihB => exact ihA.add ihB

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- **The transpose of a smoothing operator.** -/
theorem exists_transpose (hA : IsSmoothing e A) : ∃ (ι : Type) (_ : Fintype ι)
    (B : ι → (Y → ℝ) → Y → ℝ) (l : ι → W →L[ℝ] ℝ), (∀ j, IsSmoothing e (B j)) ∧
      ∀ (u : Y → W) (g : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g →
        ∫ y, A u y * g y ∂frameVolume e = ∑ j, ∫ y, l j (u y) * B j g y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {f : Y → ℝ}, Continuous f → Integrable f (frameVolume e) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction hA with
  | average hζ hη hκ R l =>
    obtain ⟨ζ', η', hζ', hη', h⟩ := exists_transpose_localAverage he hζ hη hκ R
    refine ⟨Unit, inferInstance, fun _ => _, fun _ => l,
      fun _ => average hη' hζ' (contDiff_transposeWeight hκ) R (.id ℝ ℝ), fun u g hu hg => ?_⟩
    have h1 := h (fun y => l (u y)) g (l.contMDiff.comp hu) hg
    simp only [mul_comm _ (g _)] at h1 ⊢
    simpa [mul_comm] using h1
  | @mean ζ ν hζ hν l =>
    refine ⟨Unit, inferInstance, fun _ => _, fun _ => l, fun _ => mean hν hζ (.id ℝ ℝ),
      fun u g hu hg => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.id_apply]
    calc _ = (∫ x, ν x * l (u x) ∂frameVolume e) * ∫ y, ζ y * g y ∂frameVolume e := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y => by ring)
      _ = _ := by
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun y => by ring)
  | zero => exact ⟨Empty, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim, by simp⟩
  | add hA hB ihA ihB =>
    obtain ⟨ι, _, B, l, hB', h⟩ := ihA
    obtain ⟨ι', _, B', l', hB'', h'⟩ := ihB
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim B B', Sum.elim l l', by rintro (j | j) <;> simp [*],
      fun u g hu hg => ?_⟩
    simp only [add_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← h u g hu hg,
      ← h' u g hu hg]
    exact integral_add (hint ((hA.contMDiff he hu).continuous.mul hg.continuous))
      (hint ((hB.contMDiff he hu).continuous.mul hg.continuous))

/-- **The transpose of a smoothing operator on forms**, by components. -/
theorem exists_transpose_pi {n : ℕ} {A : (Y → Fin n → ℝ) → Y → ℝ} (hA : IsSmoothing e A) :
    ∃ B : Fin n → (Y → ℝ) → Y → ℝ, (∀ k, IsSmoothing e (B k)) ∧
      ∀ (u : Y → Fin n → ℝ) (g : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin n → ℝ) ∞ u →
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g →
        ∫ y, A u y * g y ∂frameVolume e = ∫ y, ∑ k, u y k * B k g y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨ι, _, B, l, hB, h⟩ := hA.exists_transpose he
  refine ⟨fun k g y => ∑ j, l j (Pi.single k 1) * B j g y,
    fun k => sum _ fun j => (hB j).const_mul _, fun u g hu hg => ?_⟩
  have hl : ∀ j y, l j (u y) = ∑ k, u y k * l j (Pi.single k 1) := fun j y => by
    conv_lhs => rw [pi_eq_sum_univ' (u y), _root_.map_sum]
    simp
  refine (h u g hu hg).trans ((integral_finsetSum _ fun j _ => (((l j).continuous.comp
    hu.continuous).mul ((hB j).contMDiff he hg).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).symm.trans ?_)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Pi.mul_apply, Function.comp_apply, hl, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

variable [T2Space Y]

/-- Smoothing operators are bounded in square mean. -/
theorem exists_lintegral_sq_le (hA : IsSmoothing e A) : ∃ C : ℝ≥0, ∀ u : Y → W,
    ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u →
      ∫⁻ y, ‖A u y‖ₑ ^ 2 ∂frameVolume e ≤ C * ∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC⟩ := hA.exists_pow_le he
  set v := frameVolume e univ
  have hv : (v.toNNReal : ℝ≥0∞) = v := ENNReal.coe_toNNReal (measure_ne_top _ _)
  refine ⟨NNReal.sqrt (v.toNNReal * C), fun u hu =>
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_⟩
  refine (lintegral_sq_le
    ((hA.contMDiff he hu).continuous.enorm.measurable.pow_const 2).aemeasurable).trans ?_
  simp only [← pow_mul]
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul, hv, mul_assoc]
  gcongr
  exact (hC u hu).2

/-- **Smoothing operators are bounded on products** `p * h` in square mean, if `p` is bounded by a
multiple of the value of a smoothing operator. -/
theorem exists_lintegral_mul_le (hA : IsSmoothing e A) {B : (Y → ℝ) → Y → ℝ}
    (hB : IsSmoothing e B) : ∃ C : ℝ≥0, ∀ (M : ℝ≥0) (u : Y → W) (p h : Y → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ u → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ p → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h →
      (∀ y, ‖p y‖ₑ ≤ M * ‖A u y‖ₑ) → ∫⁻ y, ‖B (fun y => p y * h y) y‖ₑ ^ 2 ∂frameVolume e ≤
        C * M ^ 2 * ((∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e) * ∫⁻ y, ‖h y‖ₑ ^ 2 ∂frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨B', hB', hT⟩ := (hB.comp_clm (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 1 => ℝ) 0)).exists_transpose_pi he
  obtain ⟨C, hC⟩ := hA.exists_pow_le he
  obtain ⟨C', hC'⟩ := (hB' 0).exists_pow_le he
  refine ⟨NNReal.sqrt (C * C'), fun M u p h hu hp hh hpA => ?_⟩
  set U := ∫⁻ y, ‖u y‖ₑ ^ 2 ∂frameVolume e
  set H := ∫⁻ y, ‖h y‖ₑ ^ 2 ∂frameVolume e
  set g : Y → ℝ := fun y => p y * h y
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g := hp.mul hh
  have hBg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (B g) := hB.contMDiff he hg
  set w := B' 0 (B g)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w := (hB' 0).contMDiff he hBg
  set X := ∫⁻ y, ‖B g y‖ₑ ^ 2 ∂frameVolume e
  have hm : ∀ {f : Y → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → Measurable fun y => ‖f y‖ₑ := fun hf =>
    hf.continuous.enorm.measurable
  have hAu := hA.contMDiff he hu
  have h1 : X ≤ M * ∫⁻ y, ‖h y‖ₑ * (‖A u y‖ₑ * ‖w y‖ₑ) ∂frameVolume e := by
    have h2 := hT (fun y _ => g y) (B g) (contMDiff_pi_space.2 fun _ => hg) hBg
    simp only [ContinuousLinearMap.proj_apply, Finset.univ_unique, Finset.sum_singleton] at h2
    have h3 : X = ENNReal.ofReal (∫ y, B g y * B g y ∂frameVolume e) := by
      have h4 : Integrable (fun y => B g y * B g y) (frameVolume e) := (hBg.continuous.mul
        hBg.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun y => mul_self_nonneg _)]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, sq]
    rw [h3, h2]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.norm_eq_abs, ofReal_norm, ← lintegral_const_mul' _ _ (by simp)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    calc _ = ‖p y‖ₑ * (‖h y‖ₑ * ‖w y‖ₑ) := by
          rw [enorm_mul, enorm_mul, mul_assoc]
          rfl
      _ ≤ M * ‖A u y‖ₑ * (‖h y‖ₑ * ‖w y‖ₑ) := by
          gcongr
          exact hpA y
      _ = _ := by ring
  have h2 : (∫⁻ y, (‖A u y‖ₑ * ‖w y‖ₑ) ^ 2 ∂frameVolume e) ≤ NNReal.sqrt (C * C') * (U * X) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    simp only [mul_pow]
    refine (lintegral_mul_sq_le ((hm hAu).pow_const 2).aemeasurable
      ((hm hw).pow_const 2).aemeasurable).trans ?_
    simp only [← pow_mul]
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul, mul_mul_mul_comm]
    exact mul_le_mul' (hC u hu).2 (hC' _ hBg).2
  have h3 : X * X ≤ NNReal.sqrt (C * C') * M ^ 2 * (U * H) * X := by
    rw [← sq]
    refine (pow_le_pow_left' h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul' le_rfl ((lintegral_mul_sq_le (hm hh).aemeasurable
      ((hm hAu).mul (hm hw)).aemeasurable).trans (mul_le_mul' le_rfl h2))).trans_eq ?_
    ring
  have hX : X ≠ ⊤ := by
    have h4 := (hBg.continuous.memLp_of_hasCompactSupport (μ := frameVolume e) (p := 2)
      (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
    exact (eLpNorm_pow_eq (frameVolume e) (B g) two_ne_zero).symm.trans_ne (ENNReal.pow_ne_top h4)
  rcases eq_or_ne X 0 with h0 | h0
  · rw [h0]
    exact zero_le
  · exact (ENNReal.mul_le_mul_iff_left h0 hX).1 h3

end FurtherProofs.MonopoleKnot.IsSmoothing
