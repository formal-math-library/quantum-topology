/-
Monopole trajectories in another gauge and at other times.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Breaking
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge

/-!
# Trajectories under gauge transformations and translations

A gauge transformation of the manifold carries trajectories to trajectories with the same energy.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowOn.gaugeField`: the transforms of trajectories.
* `FurtherProofs.MonopoleKnot.IsFlowOn.shift`: the translates of trajectories.
* `FurtherProofs.MonopoleKnot.localEnergy_gaugeField`,
  `FurtherProofs.MonopoleKnot.localEnergy_shift`: their energies.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ} {I I' : Set ℝ}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

/-- Turning the values of a pair respects signs. -/
theorem turnField_neg (g : Y → ℂ) (x : MonopoleFloer.Field Y) :
    turnField he u g (-x) = -turnField he u g x :=
  Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])

/-- A trajectory at fewer times. -/
theorem IsFlowOn.mono (hz : IsFlowOn he u p I z) (h : I' ⊆ I) : IsFlowOn he u p I' z :=
  ⟨hz.1, fun t ht => hz.2 t (h ht)⟩

/-- The translates of a trajectory. -/
theorem IsFlowOn.shift (hz : IsFlowOn he u p I z) (s : ℝ) :
    IsFlowOn he u (fun t => p (t + s)) ((· + s) ⁻¹' I) fun t => z (t + s) :=
  ⟨isSmoothFamily_shift hz.1 s, fun t ht => (timeDeriv_shift z s t).trans (hz.2 (t + s) ht)⟩

/-- **Gauge transformations carry trajectories to trajectories.** -/
theorem IsFlowOn.gaugeField (hz : IsFlowOn he u p I z)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hg : g ∈ gaugeGroup Y)
    (hp : ∀ t ∈ I, ∀ x, IsSmoothField x →
      p t (MonopoleFloer.gaugeField he u g x) = turnField he u g (p t x)) :
    IsFlowOn he u p I fun t => MonopoleFloer.gaugeField he u g (z t) := by
  refine ⟨isSmoothFamily_gaugeField he hu hu0 hz.1 (G := fun _ => g)
    (contMDiff_family_of_point hg.1) fun _ => hg.2, fun t ht => ?_⟩
  have h := isSmoothField_slice hz.1 t
  rw [timeDeriv_gaugeField he g hz.1, hz.2 t ht, turnField_neg,
    ← gradient_gaugeField_of_equivariant hu0 (contMDiff_direction he u hu hu0) hg h (hp t ht _ h)]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The energy of a path is gauge invariant. -/
theorem localEnergy_gaugeField (hz : IsSmoothFamily z) (hu0 : ∀ x, u x ≠ 0) (hg : g ∈ gaugeGroup Y)
    (t : ℝ) : localEnergy e (fun t => gaugeField he u g (z t)) t = localEnergy e z t :=
  intervalIntegral.integral_congr fun s _ => by
    simp only [timeDeriv_gaugeField he g hz, fieldNorm_zero_turnField hu0 hg]

/-- The energy of a translate. -/
theorem localEnergy_shift (s t : ℝ) :
    localEnergy e (fun t => z (t + s)) t = localEnergy e z (t + s) := by
  simp only [localEnergy, timeDeriv_shift z s]
  rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2]
  ring_nf

end FurtherProofs.MonopoleKnot
