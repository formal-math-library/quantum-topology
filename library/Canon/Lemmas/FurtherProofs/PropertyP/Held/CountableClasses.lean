/-
Countably many classes of regular solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Isolated

/-!
# Regular solutions with insertions have countably many classes

The space of solutions has a countable basis, and regular solutions with insertions are isolated.

## Main result

* `FurtherProofs.PropertyP.exists_countable_isRegularWithWeight`: countably many connections
  represent the classes of gauge equivalence.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ} {δ : ℝ}
  {K₀ : ℝ≥0} {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ]
  {ht : IsTwist e q} {hK₀ : IsEmbedded he q K₀}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {hτ : IsExhaustion e τ}
  {hτG : ∀ (g : G) (x : M), τ (g • x) = τ x} {hδ : 0 ≤ δ}
  {P : Perturbation (I := I) e q} {C : Insertions e G ι κ Φ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {χ : ℕ → M → ℝ} {S : ℝ≥0}

/-- **Regular solutions with insertions have countably many classes.** -/
theorem exists_countable_isRegularWithWeight
    (hE : finrank ℝ E = 4) (hτt : HasTranslations e τ) (hS : IsSobolevPiece I e univ S)
    (hχ : IsSlowCutoff e G χ) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i) :
    ∃ T : Set (Fin 4 → M → ℍ[ℝ]), T.Countable ∧
      (∀ B ∈ T, B ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀) ∧
      ∀ A x, IsRegularWithWeight ht hK₀ hd hτ hτG hδ P C A₀ A x →
        ∃ B ∈ T, IsGaugeEquivalent e q A B := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  let P₀ : Unit → Perturbation (I := I) e q := 0
  have := SolutionSpace.secondCountableTopology (he := he) (A₀ := A₀) P₀
  let R : Set (SolutionSpace he P₀ A₀ × (ι → M)) :=
    {p | IsRegularWithWeight ht hK₀ hd hτ hτG hδ P C A₀ p.1.form p.2}
  have key : ∀ p ∈ R, {p' | p' ∈ R → IsGaugeEquivalent e q p'.1.form p.1.form} ∈ 𝓝 p := by
    rintro ⟨z, x⟩ h
    obtain ⟨r, hr, H⟩ := h.exists_isGaugeEquivalent hE hτt hS hχ hA₀ hC hrun
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (Metric.closedEBall_mem_nhds z (ENNReal.coe_pos.2 hr)) H] with
      ⟨w, x'⟩ ⟨hw, hx'⟩ h'
    have h1 := (SolutionSpace.edist_def w z).symm.trans_le hw
    exact (hx' _ _ h' (.refl _) ((le_max_left _ _).trans ((le_max_right _ _).trans h1))
      ((le_max_right _ _).trans ((le_max_right _ _).trans h1))).1
  obtain ⟨t, -, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun p hp => mem_nhdsWithin_of_mem_nhds (key p hp)
  refine ⟨(fun p => p.1.form) '' t, htc.image _, ?_, fun A x h => ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact ⟨p.1.isSolution, p.1.isNear⟩
  · have hR : ((⟨(), A, h.mem.1.1, h.mem.1.2⟩, x) : SolutionSpace he P₀ A₀ × (ι → M)) ∈ R := h
    obtain ⟨p, hp, hpA⟩ := mem_iUnion₂.1 (hcov hR)
    exact ⟨_, mem_image_of_mem _ hp, hpA hR⟩

end FurtherProofs.PropertyP
