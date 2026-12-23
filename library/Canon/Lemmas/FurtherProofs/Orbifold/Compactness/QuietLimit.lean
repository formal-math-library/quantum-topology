/-
Families of connections without concentration on orbifolds with quiet ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Cauchy
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Limit
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietPatch
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Families without concentration over orbifolds

A family of approximate solutions of the perturbed equation of anti-self-duality is considered along
an ultrafilter.  If its energy does not concentrate at points, and if it is close to the models on
the ends, then it converges to a solution modulo gauge transformations.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_eLpNorm_selfDualCurvature_le`: the perturbed
  equation bounds the self-dual curvature in Lebesgue spaces.
* `FurtherProofs.Orbifold.Perturbation.HasQuietEnds.exists_isSolution_isClose`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {P : Perturbation F} {𝓠 : Set (Perturbation F)} {𝓑 : Set (M → FormSpace)}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The self-dual curvature is bounded if the connection solves the equation far out. -/
theorem Perturbation.exists_norm_selfDualCurvature_le (P : Perturbation F) {A : M → FormSpace}
    (hA : F.IsConnection A) (hτ : ∀ R : ℝ, IsCompact {x | τ x ≤ R}) {R : ℝ}
    (h : ∀ x, R < τ x → P.equation A x = 0) : ∃ C : ℝ, ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ C := by
  obtain ⟨K, hK⟩ := (hτ R).exists_bound_of_continuousOn
    (F.isSmooth_selfDualCurvature hA.1).continuous_norm.continuousOn
  refine ⟨max K P.bound, fun i x => ?_⟩
  have h1 : ‖F.selfDualCurvature A i x‖ ≤ ‖selfDualForm (F.selfDualCurvature A) x‖ :=
    PiLp.norm_apply_le (selfDualForm (F.selfDualCurvature A) x) i.succ
  refine h1.trans ?_
  rcases le_or_gt (τ x) R with hx | hx
  · exact ((le_abs_self _).trans (hK x hx)).trans (le_max_left _ _)
  · rw [eq_neg_of_add_eq_zero_left (h x hx), norm_neg]
    exact (NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hA))).trans (le_max_right _ _)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The left side of the equation is a smooth section. -/
theorem Perturbation.isSmooth_equation (P : Perturbation F) {A : M → FormSpace}
    (hA : F.IsConnection A) : F.values.IsSmooth (P.equation A) :=
  (F.isSmooth_selfDualCurvature hA.1).add (P.isSmooth hA)

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The perturbed equation bounds the self-dual curvature** in Lebesgue spaces near points. -/
theorem Perturbation.exists_eLpNorm_selfDualCurvature_le (P : Perturbation F) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (x : M) : ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ U ⊆ V, ∀ A : M → FormSpace,
      F.IsConnection A → ∀ i, eLpNorm (F.selfDualCurvature A i) p (T.volume.restrict U) ≤
        eLpNorm (P.equation A) p (T.volume.restrict U) + Λ := by
  obtain ⟨V, hxV, hV, hVt⟩ := T.volume.exists_isOpen_measure_lt_top x
  set Λ : ℝ≥0∞ := T.volume.restrict V univ ^ p.toReal⁻¹ * ENNReal.ofReal P.bound
  have hΛ : Λ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) ?_) ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply_univ]
    exact hVt.ne
  refine ⟨Λ.toNNReal, V, hV.mem_nhds hxV, fun U hU A hA i => ?_⟩
  rw [ENNReal.coe_toNNReal hΛ]
  have h1 (y : M) : ‖F.selfDualCurvature A i y‖ ≤ ‖P.equation A y‖ + ‖P.toFun A y‖ := by
    have h2 : selfDualForm (F.selfDualCurvature A) y = P.equation A y - P.toFun A y := by
      rw [equation, Pi.add_apply, add_sub_cancel_right]
    exact (PiLp.norm_apply_le (selfDualForm (F.selfDualCurvature A) y) i.succ).trans
      ((congrArg norm h2).trans_le (norm_sub_le _ _))
  refine (eLpNorm_mono_real h1).trans ((eLpNorm_add_le
    (P.isSmooth_equation hA).stronglyMeasurable.aestronglyMeasurable.norm
    (P.isSmooth hA).stronglyMeasurable.aestronglyMeasurable.norm hp).trans (add_le_add ?_ ?_))
  · rw [eLpNorm_norm]
  · rw [eLpNorm_norm]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hU le_rfl)).trans (eLpNorm_le_of_ae_bound
      (ae_of_all _ fun y => NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le y hA))))

/-- **Families without concentration on orbifolds with quiet ends** converge to a solution. -/
theorem Perturbation.HasQuietEnds.exists_isSolution_isClose (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (h : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) {ι : Type*} {l : Ultrafilter ι}
    {A : ι → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, ∀ᶠ n in l, F.IsQuiet 𝓑 (A n) {x | t < τ x} δ)
    (hfar : ∀ᶠ n in l, ∃ R, ∀ x, R < τ x → P.equation (A n) x = 0)
    (herr : ∀ p ∈ errorExponents,
      Tendsto (fun n => eLpNorm (P.equation (A n)) p T.volume) l (𝓝 0)) :
    ∃ B, F.IsSolution P.toFun B ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) ∧ (∃ C, F.HasGap B C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
        T.IsClose K (F.gaugeTransform g (A n)) B ε := by
  have herr' : ({2, 12 / 5} : Set ℝ≥0∞) ⊆ errorExponents := by
    simp [insert_subset_iff, errorExponents]
  lift N to ℝ≥0 using hN.nonneg
  have hτ : Continuous τ := h.contMDiff.continuous
  obtain ⟨δ₁, hδ₁, hb⟩ := hQ.exists_bounded
  obtain ⟨δ₂, hδ₂, hg⟩ := hQ.exists_hasGap
  obtain ⟨t₁, ht₁⟩ := hquiet δ₁ hδ₁
  obtain ⟨t₂, ht₂⟩ := hquiet δ₂ hδ₂
  obtain ⟨C₀, hC₀⟩ := hg t₂
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff
  obtain ⟨C₁, hC₁⟩ := h.exists_isSobolevPiece_univ
  refine (P.exists_isClose_of_cauchy hE₄ hχ h.isExhaustion hN hC₁ hA (C₀ := C₀)
    (fun ε hε => QuaternionBundle.exists_gauge_of_eLpNorm hA hE (fun x => ?_) (fun ε hε => ?_) hε)
    (ht₁.mono fun n hn => ?_) (hfar.mono fun n ⟨R, hR⟩ =>
      P.exists_norm_selfDualCurvature_le (hA n) h.isCompact_le hR)
    (ht₂.mono fun n hn => hC₀ _ (hA n) hn) (fun p hp => herr p (herr' hp))
    (hfar.mono fun n hn B a hB hBb ha ha2 ha4 hae hac =>
      hQ.tendsto_zero B a ?_ hBb ?_ ha ha2 ha4 hae hac)).imp fun B h =>
        ⟨P.isSolution_iff.2 ⟨h.1, h.2.1⟩, h.2.2.1, ⟨_, h.2.2.2.1⟩, h.2.2.2.2⟩
  · obtain ⟨Λ, V, hV, h1⟩ := P.exists_eLpNorm_selfDualCurvature_le (p := 5 / 2)
      (one_le_and_ne_top (by simp [errorExponents])).1 x
    refine ⟨1 + Λ, V, hV, ?_⟩
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (herr (5 / 2) (by simp [errorExponents])) 1 one_pos]
      with n hn i
    exact (h1 V subset_rfl (A n) (hA n) i).trans (add_le_add
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn) le_rfl)
  · obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    obtain ⟨t, ht'⟩ := hquiet δ (ENNReal.coe_pos.1 hδ)
    have hU : {x | t < τ x}ᶜ = {x | τ x ≤ t} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    obtain ⟨u, hu⟩ := QuaternionBundle.exists_isPatch_of_isQuiet (l := l) hA hQ.finite
      hQ.isConnection hQ.exists_norm_le (isOpen_lt continuous_const hτ : IsOpen {x | t < τ x}) ht'
    exact ⟨u, _, hU ▸ h.isCompact_le _, hu.mono ((mul_le_mul' le_rfl hδε.le).trans_eq
      (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top))⟩
  · obtain ⟨g, hg, hgK⟩ := hb (A n) t₁ (hA n) hn
    exact ⟨_, ⟨g, hg, rfl⟩, hgK⟩
  · obtain ⟨u, hu, rfl⟩ := hB
    exact (hA n).gaugeTransform hu
  · obtain ⟨u, hu, rfl⟩ := hB
    obtain ⟨R, hR⟩ := hn
    exact ⟨R, fun x hx => norm_eq_zero.1 (by rw [P.norm_equation_gaugeTransform (hA n) hu, hR x hx,
      norm_zero])⟩

end FurtherProofs.Orbifold
