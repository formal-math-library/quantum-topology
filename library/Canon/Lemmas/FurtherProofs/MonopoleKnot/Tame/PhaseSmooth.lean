/-
Phase functions along smooth families of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasFunctions

/-!
# Phase functions along smooth families

Phase functions, and the sums of the integrals of a phase atlas, are smooth along smooth families of
pairs, parameters and test functions.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.contDiff`
* `FurtherProofs.MonopoleKnot.PhaseAtlas.contDiff_total`
-/

open scoped Manifold ContDiff
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- The integrals of a smooth family of functions. -/
theorem IsSmoothFunctionFamily.contDiff_integral {f : P → Y → ℝ} (hf : IsSmoothFunctionFamily f) :
    ContDiff ℝ ∞ fun p => ∫ y, f p y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  simpa only [one_smul, contDiffOn_univ] using ParametricManifoldIntegral.contDiffOn_integral
    (μ := frameVolume e) (w := fun _ => 1) isOpen_univ continuous_const hf.contMDiffOn

/-- **Phase functions are smooth** along smooth families of pairs. -/
theorem IsPhaseFunction.contDiff {c : L → MonopoleFloer.Field Y → ℝ}
    {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hc : IsPhaseFunction e c G) {s : P → L}
    (hs : ContDiff ℝ ∞ s) {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    ContDiff ℝ ∞ fun p => c (s p) (z p) := by
  have hz₁ : IsSmoothFunctionFamily fun p => (z p).1 := hz.1
  have hz₂ : IsSmoothFunctionFamily fun p => (z p).2 := hz.2
  induction hc with
  | const hr => exact hr.comp hs
  | form hν =>
    exact IsSmoothFunctionFamily.contDiff_integral he (contMDiff_finsetSum fun k _ =>
      (contMDiff_pi_space.1 hz₁ k).mul (contMDiff_pi_space.1 (hν.comp_left hs) k))
  | affine hA _ _ hφ hU hβ =>
    exact IsSmoothFunctionFamily.contDiff_integral he ((hφ.contDiff.contMDiff.comp
      (hA.isSmoothFunctionFamily he hz₁)).smul
        (((hU.comp_left hs).inner hz₂).add (hβ.comp_left hs)))
  | add _ _ ihc ihc' => exact ihc.add ihc'
  | congr _ h ih =>
    simpa only [(h _ _ ⟨hz₁.contMDiff _, hz₂.contMDiff _⟩).1] using ih

/-- **The integrals of a phase atlas are smooth** along smooth families. -/
theorem PhaseAtlas.contDiff_total [T2Space Y] (A : PhaseAtlas e)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {v : P → Y → A.Test} (hv : IsSmoothFunctionFamily v) {w : P → ℂ}
    (hw : ContDiff ℝ ∞ w) {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    ContDiff ℝ ∞ fun p => A.total he u (v p) (w p) (z p) := by
  obtain ⟨G, hG⟩ := A.exists_isPhaseFunction he hu hv hw
  exact hG.contDiff he contDiff_id hz

end FurtherProofs.MonopoleKnot
