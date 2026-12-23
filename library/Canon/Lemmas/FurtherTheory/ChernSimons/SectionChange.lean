/-
The Chern–Simons action of a section on a cycle under a change of the section.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.GaugeFormula
import Canon.Lemmas.Geometry.Manifold.ChainStokes

/-!
# The Chern–Simons action under a change of the section

The integral of the Chern–Simons form over a cycle changes by the integral of
`-⅙ ⟨h^*θ ∧ [h^*θ ∧ h^*θ]⟩` when the map to the total space is multiplied by `h`.

## Main results

* `FurtherTheory.chainIntegral_smul_chernSimonsForm`: the formula.
-/

open Bundle MulOpposite Manifold PrincipalBundle
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}

/-- **The Chern–Simons action of a section on a cycle** under a change of the section. -/
theorem chainIntegral_smul_chernSimonsForm (pol : LieGroup.invariantForms I G (1 + 1))
    (Θ : P.connections I IP hP) {r : M → P.E} {h : M → G} (hr : ContMDiff IM IP ∞ r)
    (hh : ContMDiff IM I ∞ h) {x : SmoothSimplex IM M 3 →₀ ℤ} (hx : chainBoundary 2 x = 0) :
    chainIntegral IM (pullback IM IP (fun y => op (h y) • r y)
        (P.chernSimonsForm I IP (k := 1) pol Θ)) x =
      chainIntegral IM (pullback IM IP r (P.chernSimonsForm I IP (k := 1) pol Θ)) x +
        chainIntegral IM (pullback IM I h (WessZuminoWitten.form pol)) x := by
  have h0 := isSmoothForm_pullback_chernSimonsForm pol Θ hr
  have h1 := WessZuminoWitten.isSmoothForm_gaugeForm pol
    (IsConnection.isSmoothForm_comp_mfderiv Θ.2 hr) hh
  have h2 : IsSmoothForm IM (pullback IM I h (WessZuminoWitten.form pol)) :=
    (WessZuminoWitten.isSmoothForm_form pol).pullback hh
  rw [pullback_smul_chernSimonsForm pol Θ hr hh, chainIntegral_add (h0.add h1.extDeriv) h2,
    chainIntegral_add h0 h1.extDeriv, chainIntegral_extDeriv_three h1, hx, map_zero, add_zero]

end FurtherTheory
