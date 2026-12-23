/-
The infinite-volume spectral flow of a weight with the decay of the source.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.FlowBound
import Canon.Lemmas.FurtherTheorems.SpectralFlow.NormedFlow
import Canon.Lemmas.FurtherTheorems.SpectralFlow.StateTransport
import Canon.Lemmas.FurtherTheorems.SpectralFlow.WeightFilter

/-!
# The infinite-volume spectral flow of a weight

A weight that decays like `exp (-(2 / 7) γ t / log (γ t) ^ 2)` gives spectral flows in finite
volumes that converge to the flow of an interaction, of finite norm for the decay function that
belongs to any Lieb–Robinson velocity.

* `FurtherTheorems.SpectralFlow.exists_weightFlow`: the interaction and the limits.
-/

open Filter Topology Set
open Quantum.Lattice Quantum.SpectralFlow StandardForms.SpectralFlow
open FurtherTheorems.AutomorphicEquivalence

namespace FurtherTheorems.SpectralFlow

variable {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {F : ℝ → ℝ} {d : Γ → ℕ} {A : Type*}
  [CStarAlgebra A] {ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ℝ → ∀ X : Finset Γ, VolumeOp d X} {w : ℝ → ℝ} {C γ δ : ℝ}

/-- **The spectral flow of a weight** on a set of sites of polynomial growth, and the interaction
that generates it. -/
theorem exists_weightFlow
    (hball : ∃ κ ν : ℝ, ∀ (x : Γ) (r : ℝ) (S : Finset Γ), 1 ≤ r → (∀ y ∈ S, dist x y ≤ r) →
      (S.card : ℝ) ≤ κ * r ^ ν)
    (hF : IsDecayFunction Γ F C)
    (hFgrowth : ∃ C : ℝ, ∀ r, 1 < r → Real.exp (-δ * r / Real.log r ^ 2) ≤ C * F r)
    (hι : IsQuasiLocalAlgebra d ι) (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hdiff : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (hnorm : ∃ a > 0, interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1) Φ < ⊤ ∧
      interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1)
        (fun s X => (X.card : ℂ) • derivWithin (fun r => Φ r X) (Icc 0 1) s) < ⊤)
    (hγ : 0 < γ) (hw : MeasureTheory.Integrable w) (hdec : ∃ K T, ∀ t, T ≤ |t| →
      |w t| ≤ K * |t| * Real.exp (-(2 / 7) * (γ * |t|) / Real.log (γ * |t|) ^ 2)) :
    MeasureTheory.Integrable (Quantum.SpectralFlow.filter w) ∧
    ∃ Ψ : ℝ → ∀ X : Finset Γ, VolumeOp d X, (∀ s X, IsSelfAdjoint (Ψ s X)) ∧
      (∀ X, Continuous fun s => Ψ s X) ∧
      (∀ a > 0, ∀ v > 0, HasLiebRobinsonBound F Φ a v → ∀ μ > 0, μ < 2 / 7 - δ →
        interactionNorm (flowDecay F μ (γ / (8 * v))) (Icc (0 : ℝ) 1) Ψ < ⊤ ∧
        ∃ G C, IsDecayFunction Γ G C ∧ (∀ r, 0 ≤ r → G r ≤ flowDecay F μ (γ / (8 * v)) r) ∧
          interactionNorm G (Icc (0 : ℝ) 1) Ψ < ⊤) ∧
      ∀ Λ : ℕ → Finset Γ, Tendsto Λ atTop atTop → ∃ α : ℝ → A ≃⋆ₐ[ℂ] A,
        (∀ a, TendstoUniformlyOn (fun n s => flow (Quantum.SpectralFlow.filter w)
          (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s a) (fun s => α s a) atTop
          (Icc 0 1)) ∧
        ∃ U : ∀ X : Finset Γ, ℝ → VolumeOp d X,
          (∀ X, IsPropagator (fun r => -volumeHamiltonian (Ψ r) X) 0 (U X)) ∧
          ∀ a, TendstoUniformlyOn (fun X s => star (ι X (U X s)) * a * ι X (U X s))
            (fun s => α s a) atTop (Icc 0 1) := by
  obtain ⟨κ, ν, hball⟩ := hball
  obtain ⟨G, hG⟩ := exists_siteGeometry hball
  obtain ⟨hwi, hdec⟩ := integrable_filter hw hγ (η₀ := 2 / 7) (by norm_num)
    fun η hη => exists_le_exp_of_le_mul_exp hγ (by norm_num) hη hdec
  obtain ⟨Ψ, hΨ, hΨc, hnormΨ, hlim⟩ := exists_normedFlow G hG hF hι hsa hdiff hnorm hwi.neg hγ
    (show (0 : ℝ) < 2 / 7 by norm_num) fun η hη => by simpa using hdec η hη
  refine ⟨hwi, fun s X => -Ψ s X, fun s X => IsSelfAdjoint.neg (R := VolumeOp d X) (hΨ s X),
    fun X => (hΨc X).neg, fun a ha v hv hLR μ hμ hμδ => ?_, fun Λ hΛ => ?_⟩
  · obtain ⟨ν, hν, hν'⟩ := exists_between (show max (μ + δ) 0 < 2 / 7 from
      max_lt (by linarith) (by norm_num))
    obtain ⟨g, C', hg, hgF, K, hK, hle⟩ := exists_decayFunction G hG hF.pos hF.antitoneOn hFgrowth
      (show 0 < γ / (8 * v) by positivity) ((le_max_right _ _).trans_lt hν)
      ((le_max_left _ _).trans_lt hν)
    have h := hnormΨ a ha v hv hLR ν ((le_max_right _ _).trans hν.le) hν'
    simp only [interactionNorm_neg]
    exact ⟨h _ K (fun r hr => (hg.pos r hr).trans_le (hgF r hr)) hK fun r hr =>
      (hle r hr).trans (mul_le_mul_of_nonneg_left (hgF r hr) hK), g, C', hg, hgF,
      h g K hg.pos hK hle⟩
  · obtain ⟨α, hα, hlim⟩ := hlim Λ hΛ
    simp only [neg_neg] at hα
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hmaps : MapsTo (fun s : ℝ => ((0 : ℝ), s)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun s hs =>
      ⟨h0, hs⟩
    choose U hU using fun X => exists_isPropagator_extend
      (continuousOn_volumeHamiltonian (fun Y => (hΨc Y).continuousOn) X) fun r _ =>
        isSelfAdjoint_volumeHamiltonian X (hΨ r)
    exact ⟨α 0, fun a => ((hα a).comp _).mono hmaps, fun X => U X 0, fun X => by
      simpa only [volumeHamiltonian_neg, neg_neg] using (hU X).2.2.2.2.2.1 0 h0, fun a =>
      ((hlim U (fun X => (hU X).2.2.2.2.2.1) a).comp _).mono hmaps⟩

end FurtherTheorems.SpectralFlow
