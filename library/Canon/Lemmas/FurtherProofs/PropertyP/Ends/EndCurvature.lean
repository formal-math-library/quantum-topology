/-
The curvature of connections of finite energy tends to zero on torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndDecay

/-!
# The curvature far out

The curvature of a connection of finite energy which is anti-self-dual far out on the torus ends of
a framed four-manifold tends to zero there.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_energy_le`: there is little energy far out.
* `FurtherProofs.PropertyP.IsTorusTime.exists_norm_curvature_le`: the curvature is small far out.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsTorusTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- There is little energy far out. -/
theorem exists_energy_le (h : IsTorusTime τ Φ)
    (hint : Integrable (energyDensity he A) (frameVolume e)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t, T ≤ t → ∫ x in {x | τ x ∈ Icc (t - 1) (t + 1)},
      energyDensity he A x ∂frameVolume e ≤ ε := by
  have h1 := tendsto_setIntegral_of_antitone (μ := frameVolume e) (f := energyDensity he A)
    (s := fun t : ℝ => {x | t ≤ τ x})
    (fun t => (isClosed_le continuous_const h.contMDiff.continuous).measurableSet)
    (fun s t hst x hx => hst.trans hx) ⟨0, hint.integrableOn⟩
  have h2 : ⋂ t : ℝ, {x | t ≤ τ x} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h3 : τ x + 1 ≤ τ x := mem_iInter.1 hx (τ x + 1)
    linarith
  rw [h2, setIntegral_empty] at h1
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h1.eventually_le_const hε)
  refine ⟨T + 1, fun t ht => (setIntegral_mono_set hint.integrableOn
    (ae_of_all _ fun x => energyDensity_nonneg he A x) (LE.le.eventuallyLE fun x hx => ?_)).trans
      (hT (t - 1) (by linarith))⟩
  exact hx.1

variable [BoundarylessManifold I M] [T2Space M] [Finite κ]

/-- **The curvature is small far out.** -/
theorem exists_norm_curvature_le (h : IsTorusTime τ Φ) (ht : IsTwist e q) (hq : HasNoInvariants q)
    (hA : IsConnection I q A) (hint : Integrable (energyDensity he A) (frameVolume e))
    (hR : ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A i x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ δ := by
  obtain ⟨ε, hε, r, -, C, hC⟩ := h.exists_energyDensity_le_exp he ht hq hδ
  obtain ⟨T, hT⟩ := h.exists_energy_le hint hε
  obtain ⟨R, hR⟩ := hR
  refine ⟨max 5 (max (R + 5) (T + 2)), fun x hx i j => ?_⟩
  simp only [max_lt_iff] at hx
  obtain ⟨h5, hRx, hTx⟩ := hx
  refine (Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i j x)).trans
    (hC A (τ x) hA (by linarith) (fun y hy => hR y (by linarith))
      (fun t ht => hT t (by linarith)) x le_rfl).1

end FurtherProofs.PropertyP.IsTorusTime
