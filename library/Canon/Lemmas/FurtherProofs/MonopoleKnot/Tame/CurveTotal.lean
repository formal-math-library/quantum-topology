/-
The integrals of a phase atlas against the functions of a curve through all directions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ParameterCurve

/-!
# Integrals against the functions of a curve

The integrals of a phase atlas against the functions of a curve through all directions contain the
small multiples of all rational combinations of the integrals against the dense sequence.

## Main results

* `FurtherProofs.MonopoleKnot.PhaseAtlas.total_sum`
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_total_curve_eq`
-/

open scoped Manifold ContDiff
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.PhaseAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (P : PhaseAtlas e)
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

/-- The integrals against a combination of test functions. -/
theorem total_sum {ι : Type*} {v : ι → Y → P.Test} (hv : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ (v i))
    (s : Finset ι) (c : ι → ℝ) (w : ℂ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    P.total he u (fun y => ∑ i ∈ s, c i • v i y) w x = ∑ i ∈ s, c i * P.total he u (v i) w x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ fun _ : Y => (0 : P.Test) := contMDiff_const
    simpa using P.total_add_smul he hu h0 h0 1 w hx
  | insert i s hi ih =>
    have h := P.total_add_smul he hu (contMDiff_finsetSum (t := s) fun j _ =>
      ((c j) • ContinuousLinearMap.id ℝ P.Test).contMDiff.comp (hv j)) (hv i) (c i) w hx
    rw [Finset.sum_insert hi, ← ih, add_comm]
    exact (congrArg (fun v => P.total he u v w x) (funext fun y =>
      (Finset.sum_insert hi).trans (add_comm _ _))).trans h

/-- **The integrals against the functions of the curve.** -/
theorem exists_total_curve_eq (V : DenseCurve Y P.Test) (c : ℕ →₀ ℚ) :
    ∃ τ₀ > 0, ∀ τ ∈ Icc (0 : ℝ) τ₀, ∃ s ∈ Icc (0 : ℝ) 1, ∀ w x, IsSmoothField x →
      P.total he u (V.curve s) w x = τ * c.sum fun n b => b * P.total he u (V.seq n) w x := by
  obtain ⟨τ₀, h0, h⟩ := V.exists_curve_eq c
  refine ⟨τ₀, h0, fun τ hτ => ?_⟩
  obtain ⟨s, hs, h1⟩ := h τ hτ
  refine ⟨s, hs, fun w x hx => ?_⟩
  have h2 := P.total_sum he hu V.contMDiff_seq c.support (fun n => τ * c n) w hx
  simp only [mul_assoc, ← Finset.mul_sum] at h2
  refine (congrArg (fun v => P.total he u v w x) (funext fun y => ?_)).trans h2
  simp [h1, Finsupp.sum, Finset.smul_sum, smul_smul]

end FurtherProofs.MonopoleKnot.PhaseAtlas
