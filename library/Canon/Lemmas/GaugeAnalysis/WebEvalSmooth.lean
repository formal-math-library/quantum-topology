/-
Cylinder functions are smooth along smooth families of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebValueFamily
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral

/-!
# Smoothness of cylinder functions

The value at a point of the disc is smooth in the connection and the point, and the density vanishes
near the edge of the disc; so the mean over the disc is smooth along every smooth family of
connections.

## Main results

* `GaugeAnalysis.contDiff_eval`: smoothness along families.
-/

open scoped Manifold ContDiff
open Set Filter InstantonWeb MeasureTheory

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- **Cylinder functions are smooth** along smooth families of connections. -/
theorem contDiff_eval (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w))) {Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {Bf : Z → FrameOneForm A}
    (hBc : ∀ z, P.IsConnection (Bf z)) (hBs : IsSmoothFormFamily Bf) :
    ContDiff ℝ ∞ fun z => D.eval L (Bf z) := by
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  refine contDiffOn_univ.1 (AngularForm.contDiffOn_integral (μ := volume) (R := fun _ => r)
    (f := fun z y => D.value L (Bf z) y * D.μ y) isOpen_univ
    (contDiff_iff_contDiffAt.2 fun x => ?_).contDiffOn continuousOn_const fun z _ y hy =>
      le_of_not_gt fun h => hy (by simp [hμ y h.le]))
  by_cases hx : ‖x.2‖ < 1
  · exact (contDiffAt_value hBc hBs x.1 hx).mul (D.contDiff_μ.contDiffAt.comp x contDiffAt_snd)
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually
      (eventually_ge_nhds (show r < ‖x.2‖ from hr.trans_le (le_of_not_gt hx)))] with x' hx'
    simp [Function.HasUncurry.uncurry, hμ x'.2 hx']

end GaugeAnalysis

end
