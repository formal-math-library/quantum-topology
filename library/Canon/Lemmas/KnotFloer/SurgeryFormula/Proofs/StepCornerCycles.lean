/-
The corners of a step with the cores are cycles.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FlatPairCycles
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.WaveCoreFlat

/-!
# The cycles of a step and the cores

In the quadruple of two steps both pairs with the cores have one value on every domain out of the
tunnels, so each is a flat table of lenses, and their generators through all tops are cycles of
the twisted sums for generic paths.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.holdsForGenericPath_cycle_upper`,
  `holdsForGenericPath_cycle_lower`: the cycles of the two pairs.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Weighted HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace KnotFloer.SurgeryFormula.IsStepSystem

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ}
  {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  {x₀ : S} (hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i))
  (hadm : (D.quadruple x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (D.quadruple x₀ hx₀))
  (I : MinusParity.SystemInputs) (k m : ℕ) {w : Fin 3 → S} (hw₀ : w 0 = x₀)

include I hadm hw₀

/-- The cycles of one of the two pairs. -/
theorem holdsForGenericPath_cycle_of_pair [Fact (1 ≤ (3 : ℝ≥0∞))] {i : Fin 4} (hi : i ≠ 3)
    {u : ℝ × ℝ} {γu : Circle → S} (he : stepFamilies F v' v γ' γ i = waveFamily F u γu)
    (hP : IsMovePair F u 0 γu (F.core F.μ))
    (hw : ∀ l, w l ∈ tunnelOutside F (waveFamily F u γu) F.core)
    (hone : ∀ {x y : Gen (waveFamily F u γu) F.core}
      {φ : WhitneyClass (torus (range ∘ waveFamily F u γu)) (torus (range ∘ F.core)) x.1 y.1}
      {f : S → ℤ}, IsDomain (range ∘ waveFamily F u γu) (range ∘ F.core) φ f →
      ∀ p ∈ tunnelOutside F (waveFamily F u γu) F.core,
      ∀ p' ∈ tunnelOutside F (waveFamily F u γu) F.core, f p = f p') :
    (Δ.pairData i 3 hi).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ z₀ : Gen (stepFamilies F v' v γ' γ i) F.core,
        (∀ l, l ≠ F.μ → topPoint F.band u 0 l ∈ SymmetricProductSpace.points z₀.1) → ∀ y,
          discSum (twistedValue k m) (stepFamilies F v' v γ' γ i) F.core w J z₀ y = 0 := by
  rw [← he] at hone hw
  have hW : IsWavePair F ((2 : ℝ) • u) ((2 : ℝ) • (0 : ℝ × ℝ)) (stepFamilies F v' v γ' γ i)
      F.core := by
    rw [he]
    simpa only [waveFamily_core] using hP.isWavePair
  obtain ⟨Tb, hT⟩ := hW.exists_table
  obtain ⟨G, hG, hd, hz⟩ := holdsForGenericPath_discSum_eq_zero_of_flat Δ I rfl hadm
    (i := i) (j := 3) hi (T := Tb) (e := Sum.inl) (m₀ := (0 : Fin 1)) (w := w)
    Sum.inl_injective hT.quarter hT.quarter_other hT.closed (fun x => hT.choice hW.family x.2)
    IsWaveTable.two_le hw₀ hw (fun l => (hw l).1)
    (fun x y φ f hf p hp p' hp' => hone hf p hp p' hp') k m
  refine ⟨G, hG, hd, fun J hJ z₀ hz₀ y => hz J hJ z₀
    (hT.lowerCount_eq_zero hW.family z₀.2 fun l hl => ?_) y⟩
  rw [IsMovePair.topPoint_tunnelBand]
  exact hz₀ l hl

/-- **The corners of the upper step and the cores are cycles.** -/
theorem holdsForGenericPath_cycle_upper [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hw : ∀ l, w l ∈ tunnelOutside F (waveFamily F v' γ') F.core)
    (hε : 0 < ε) (hεη : |b' - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι) :
    (Δ.pairData 1 3 (by decide)).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ z₀ : Gen (waveFamily F v' γ') F.core,
        (∀ l, l ≠ F.μ → topPoint F.band v' 0 l ∈ SymmetricProductSpace.points z₀.1) → ∀ y,
          discSum (twistedValue k m) (waveFamily F v' γ') F.core w J z₀ y = 0 :=
  D.holdsForGenericPath_cycle_of_pair hx₀ hadm Δ I k m hw₀ (i := 1) (by decide) rfl
    (D.upper.isMovePair_wave_core D.waves.small' (fun e => D.waves.det_ne (by simp [e]))
      D.preconnected') hw fun hg _ hp _ hp' => D.upper.wave_core_flat D.waves.small'
        (fun e => D.waves.det_ne (by simp [e])) D.preconnected' hε hεη hι hg hp hp'

/-- **The corners of the lower step and the cores are cycles.** -/
theorem holdsForGenericPath_cycle_lower [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hw : ∀ l, w l ∈ tunnelOutside F (waveFamily F v γ) F.core)
    (hε : 0 < ε) (hεη : |b - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι) :
    (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ z₀ : Gen (waveFamily F v γ) F.core,
        (∀ l, l ≠ F.μ → topPoint F.band v 0 l ∈ SymmetricProductSpace.points z₀.1) → ∀ y,
          discSum (twistedValue k m) (waveFamily F v γ) F.core w J z₀ y = 0 :=
  D.holdsForGenericPath_cycle_of_pair hx₀ hadm Δ I k m hw₀ (i := 2) (by decide) rfl
    (D.lower.isMovePair_wave_core D.waves.small (fun e => D.waves.det_ne (by simp [e]))
      D.preconnected) hw fun hg _ hp _ hp' => D.lower.wave_core_flat D.waves.small
        (fun e => D.waves.det_ne (by simp [e])) D.preconnected hε hεη hι hg hp hp'

end KnotFloer.SurgeryFormula.IsStepSystem

end
