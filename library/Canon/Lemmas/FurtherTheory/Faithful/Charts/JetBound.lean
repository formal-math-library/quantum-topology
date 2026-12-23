/-
Bounds of the derivatives of equivariant functions over compact sets of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Poincare
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes

/-!
# Bounds of equivariant functions over compact sets

For a unitary representation without invariant vectors of a cocompact group of Moebius
transformations, an equivariant function and its derivatives are bounded, in square mean over
every compact set, by its `∂̄` over a cut-off.

## Main results

* `FurtherTheory.Faithful.IsCutoff.exists_integral_jet_le`
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

variable {χ : ℂ → ℝ}

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- The mean of an invariant density over a compact set is bounded by that over the cut-off. -/
theorem IsCutoff.exists_setIntegral_le (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {L : Set ℂ}
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ → V, ContinuousOn q upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖deriv (moebius (ι γ)) z‖ * ‖q (moebius (ι γ) z)‖ = ‖q z‖) →
      ∫ z in L, ‖q z‖ ^ 2 ≤ C * ∫ z, χ z * ‖q z‖ ^ 2 := by
  obtain ⟨ν, M, hM, -, hν, hνL⟩ := h.exists_weight hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.nonneg hχ.periodize_eq
  obtain ⟨C, hC, hCL⟩ := hνL L hL hLU
  refine ⟨(C * M).toReal, ENNReal.toReal_nonneg, fun q hq hinv => ?_⟩
  have hm : AEMeasurable (fun z => ‖q z‖ₑ ^ 2) (volume.restrict upperHalfPlaneSet) :=
    (hq.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).enorm.pow_const 2
  have h1 := hν _ hm fun γ z hz => by
    rw [← mul_pow, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), hinv γ z hz,
      ofReal_norm]
  have h2 : ∫⁻ z in L, ‖q z‖ₑ ^ 2 ≤ C * M * ∫⁻ z in upperHalfPlaneSet,
      ENNReal.ofReal (χ z) * ‖q z‖ₑ ^ 2 := by
    rw [mul_assoc, ← h1, ← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hCL le_rfl
  have e1 : ENNReal.ofReal (∫ z in L, ‖q z‖ ^ 2) = ∫⁻ z in L, ‖q z‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun z => ‖q z‖ ^ 2)
      (((hq.mono hLU).norm.pow 2).integrableOn_compact hL)
      (Eventually.of_forall fun z => sq_nonneg _)]
    exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ENNReal.ofReal (∫ z, χ z * ‖q z‖ ^ 2) = ∫⁻ z in upperHalfPlaneSet,
      ENNReal.ofReal (χ z) * ‖q z‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun z => χ z * ‖q z‖ ^ 2)
      (Continuous.integrable_of_hasCompactSupport
      (ContinuousOn.continuous_of_tsupport_subset
        (hχ.contDiff.continuous.continuousOn.mul (hq.norm.pow 2)) isOpen_upperHalfPlaneSet
        ((tsupport_mul_subset_left (f := χ)).trans hχ.tsupport_subset))
      hχ.hasCompactSupport.mul_right) (Eventually.of_forall fun z =>
        mul_nonneg (hχ.nonneg z) (sq_nonneg _)), ← lintegral_indicator
          isOpen_upperHalfPlaneSet.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ upperHalfPlaneSet
    · rw [indicator_of_mem hz, ENNReal.ofReal_mul (hχ.nonneg z), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    · simp [hz, image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  rw [← e1, ← e2, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC hM),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun z =>
    mul_nonneg (hχ.nonneg z) (sq_nonneg _)))).1 h2

omit [FiniteDimensional ℂ V] in
/-- The derivative of an equivariant function is bounded, in square mean over a compact set, by its
`∂̄`. -/
theorem IsCutoff.exists_setIntegral_fderiv_le (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ → V, IsAffineEquivariant ι R 0 x →
      ContDiffOn ℝ ∞ x upperHalfPlaneSet →
      ∫ z in K, ‖fderiv ℝ x z‖ ^ 2 ≤ C * ∫ z, χ z * ‖dzbar x z‖ ^ 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := hχ.exists_setIntegral_le (V := V) h hK hKU
  refine ⟨4 * C₁, by positivity, fun x hx hd => ?_⟩
  have hd1 : ContDiffOn ℝ 1 x upperHalfPlaneSet := hd.of_le (by norm_num)
  obtain ⟨hA, hB⟩ := continuousOn_dz isOpen_upperHalfPlaneSet hd1
  have hfd := hd1.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl
  have hEE := hχ.integral_sq_dz_eq h hx hd
  have hinv := fun γ z (hz : z ∈ upperHalfPlaneSet) => hx.dz_moebius hd1 γ hz
  have b1 := h1 _ hA fun γ z hz => by
    rw [← norm_smul, (hinv γ z hz).1, LinearIsometryEquiv.norm_map]
  have b2 := h1 _ hB fun γ z hz => by
    rw [← RCLike.norm_conj, ← norm_smul, (hinv γ z hz).2, LinearIsometryEquiv.norm_map]
  rw [hEE] at b1
  have hint : ∀ {f : ℂ → V}, ContinuousOn f upperHalfPlaneSet →
      IntegrableOn (fun z => ‖f z‖ ^ 2) K := fun hf =>
    ((hf.mono hKU).norm.pow 2).integrableOn_compact hK
  calc ∫ z in K, ‖fderiv ℝ x z‖ ^ 2 ≤ ∫ z in K, (2 * ‖dz x z‖ ^ 2 + 2 * ‖dzbar x z‖ ^ 2) := by
        refine integral_mono (((hfd.mono hKU).norm.pow 2).integrableOn_compact hK)
          (((hint hA).const_mul 2).add ((hint hB).const_mul 2)) fun z => ?_
        have := norm_fderiv_le_dz x z
        nlinarith [sq_nonneg (‖dz x z‖ - ‖dzbar x z‖), norm_nonneg (fderiv ℝ x z)]
    _ ≤ _ := by
        rw [integral_add ((hint hA).const_mul 2) ((hint hB).const_mul 2), integral_const_mul,
          integral_const_mul]
        linarith

/-- **The inequality of Poincaré**: without invariant vectors an equivariant function and its
derivatives are bounded, in square mean over a compact set, by its `∂̄`. -/
theorem IsCutoff.exists_integral_jet_le (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hR : ∀ v, (∀ γ, R γ v = v) → v = 0) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ → V, IsAffineEquivariant ι R 0 x →
      ContDiffOn ℝ ∞ x upperHalfPlaneSet →
      ∫ z in L, (‖x z‖ ^ 2 + ‖dz x z‖ ^ 2 + ‖dzbar x z‖ ^ 2) ≤
        C * ∫ z, χ z * ‖dzbar x z‖ ^ 2 := by
  obtain ⟨K, C₀, hK, hKU, hC₀, h0⟩ := exists_lintegral_enorm_sq_le (ι := ι) hR hL hLU
  obtain ⟨C₁, hC₁, h1⟩ := hχ.exists_setIntegral_fderiv_le (R := R) h hK hKU
  obtain ⟨C₂, hC₂, h2⟩ := hχ.exists_setIntegral_le (V := V) h hL hLU
  refine ⟨C₀.toReal * C₁ + 2 * C₂, by positivity, fun x hx hd => ?_⟩
  have hd1 : ContDiffOn ℝ 1 x upperHalfPlaneSet := hd.of_le (by norm_num)
  obtain ⟨hA, hB⟩ := continuousOn_dz isOpen_upperHalfPlaneSet hd1
  have hfd := hd1.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl
  set E := ∫ z, χ z * ‖dzbar x z‖ ^ 2 with hE
  have hEE : ∫ z, χ z * ‖dz x z‖ ^ 2 = E := hχ.integral_sq_dz_eq h hx hd
  have hinv := fun γ z (hz : z ∈ upperHalfPlaneSet) => hx.dz_moebius hd1 γ hz
  have hint : ∀ {K : Set ℂ} {f : ℂ → V}, IsCompact K → K ⊆ upperHalfPlaneSet →
      ContinuousOn f upperHalfPlaneSet → IntegrableOn (fun z => ‖f z‖ ^ 2) K := fun hK hKU hf =>
    ((hf.mono hKU).norm.pow 2).integrableOn_compact hK
  have e1 := h1 x hx hd
  -- the function
  have e2 : ∫ z in L, ‖x z‖ ^ 2 ≤ C₀.toReal * ∫ z in K, ‖fderiv ℝ x z‖ ^ 2 := by
    have h3 := h0 x hx hd1
    have a1 : ∀ {F : Type _} [NormedAddCommGroup F] {K : Set ℂ} {f : ℂ → F},
        IntegrableOn (fun z => ‖f z‖ ^ 2) K →
        ∫⁻ z in K, ‖f z‖ₑ ^ 2 = ENNReal.ofReal (∫ z in K, ‖f z‖ ^ 2) := fun hf => by
      rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun z => sq_nonneg _)]
      exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [a1 (hint hL hLU hd.continuousOn),
      a1 (((hfd.mono hKU).norm.pow 2).integrableOn_compact hK), ← ENNReal.ofReal_toReal hC₀,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg fun z => sq_nonneg _))).1 h3
  have e3 : ∫ z in L, (‖x z‖ ^ 2 + ‖dz x z‖ ^ 2 + ‖dzbar x z‖ ^ 2) =
      (∫ z in L, ‖x z‖ ^ 2) + (∫ z in L, ‖dz x z‖ ^ 2) + ∫ z in L, ‖dzbar x z‖ ^ 2 := by
    rw [← integral_add (hint hL hLU hd.continuousOn) (hint hL hLU hA)]
    exact integral_add ((hint hL hLU hd.continuousOn).add (hint hL hLU hA)) (hint hL hLU hB)
  have b1 := h2 _ hA fun γ z hz => by
    rw [← norm_smul, (hinv γ z hz).1, LinearIsometryEquiv.norm_map]
  have b2 := h2 _ hB fun γ z hz => by
    rw [← RCLike.norm_conj, ← norm_smul, (hinv γ z hz).2, LinearIsometryEquiv.norm_map]
  rw [hEE] at b1
  rw [← hE] at b2
  have := mul_le_mul_of_nonneg_left e1 (ENNReal.toReal_nonneg (a := C₀))
  rw [e3]
  linarith

end FurtherTheory.Faithful
