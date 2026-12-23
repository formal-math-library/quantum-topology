/-
Families of connections without concentration on manifolds with quiet ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Cauchy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Limit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietPatch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Families without concentration

A family of approximate solutions of the perturbed equation of anti-self-duality is considered along
an ultrafilter. If its energy does not concentrate at points, and if it is close to the models on
the ends, then it converges to a solution modulo gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasQuietEnds.exists_isSolution_isClose`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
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

/-- **Families without concentration on manifolds with quiet ends** converge to a solution. -/
theorem Perturbation.HasQuietEnds.exists_isSolution_isClose (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (h : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) {ι : Type*} {l : Ultrafilter ι}
    {A : ι → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    {S : Set M} (hS : S.Finite) (hF : ∀ x ∉ S, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V,
      ∀ i, ‖F.selfDualCurvature (A n) i y‖ ≤ Λ)
    (hquiet : ∀ δ : ℝ≥0, 0 < δ → ∃ t, ∀ᶠ n in l, F.IsQuiet 𝓑 (A n) {x | t < τ x} δ)
    (hfar : ∀ᶠ n in l, ∃ R, ∀ x, R < τ x → P.equation (A n) x = 0)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
      Tendsto (fun n => eLpNorm (P.equation (A n)) p T.volume) l (𝓝 0)) :
    ∃ B, F.IsSolution P.toFun B ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) ∧ (∃ C, F.HasGap B C) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
        T.IsClose K (F.gaugeTransform g (A n)) B ε := by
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
    (fun ε hε => QuaternionBundle.exists_gauge_of_isolated hA hE hS hF (fun ε hε => ?_) hε)
    (ht₁.mono fun n hn => ?_) (hfar.mono fun n ⟨R, hR⟩ =>
      P.exists_norm_selfDualCurvature_le (hA n) h.isCompact_le hR)
    (ht₂.mono fun n hn => hC₀ _ (hA n) hn) herr (hfar.mono fun n hn B a hB hBb ha ha2 ha4 hae hac =>
      hQ.tendsto_zero B a ?_ hBb ?_ ha ha2 ha4 hae hac)).imp fun B h =>
        ⟨P.isSolution_iff.2 ⟨h.1, h.2.1⟩, h.2.2.1, ⟨_, h.2.2.2.1⟩, h.2.2.2.2⟩
  · obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    obtain ⟨t, ht'⟩ := hquiet δ (ENNReal.coe_pos.1 hδ)
    obtain ⟨b, hb⟩ := (hS.image τ).bddAbove
    set r := max t (b + 1)
    have hU : {x | r < τ x}ᶜ = {x | τ x ≤ r} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    obtain ⟨u, hu⟩ := QuaternionBundle.exists_isPatch_of_isQuiet (l := l) hA hQ.finite
      hQ.isConnection hQ.exists_norm_le (isOpen_lt continuous_const hτ : IsOpen {x | r < τ x})
      (ht'.mono fun n hn => hn.mono (fun x (hx : r < τ x) => (le_max_left _ _).trans_lt hx) le_rfl)
    refine ⟨u, _, hU ▸ h.isCompact_le _, fun x hx => ?_, ?_⟩
    · rw [hU]
      refine interior_maximal (fun y (hy : τ y < r) => hy.le) (isOpen_lt hτ continuous_const) ?_
      exact lt_max_of_lt_right ((hb (mem_image_of_mem τ hx)).trans_lt (lt_add_one b))
    · exact hu.mono ((mul_le_mul' le_rfl hδε.le).trans_eq
        (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top))
  · obtain ⟨g, hg, hgK⟩ := hb (A n) t₁ (hA n) hn
    exact ⟨_, ⟨g, hg, rfl⟩, hgK⟩
  · obtain ⟨u, hu, rfl⟩ := hB
    exact (hA n).gaugeTransform hu
  · obtain ⟨u, hu, rfl⟩ := hB
    obtain ⟨R, hR⟩ := hn
    exact ⟨R, fun x hx => norm_eq_zero.1 (by rw [P.norm_equation_gaugeTransform (hA n) hu, hR x hx,
      norm_zero])⟩

end FurtherProofs.InstantonKnot
