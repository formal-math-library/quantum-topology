/-
Suitable exact perturbations of the Seiberg-Witten equations in monopole Floer theory.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.SeibergWitten.Count

/-!
# Pairs with the spinor doubled

* `FurtherProofs.MonopoleKnot.doubledPair`: the pair `(2 Φ, a)`, in which the library writes the
  Seiberg-Witten equations.
* `FurtherProofs.MonopoleKnot.contMDiff_doubledPair`: the pair with the spinor doubled is smooth.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Set Manifold MeasureTheory SeibergWitten
open MonopoleFloer (IsSmoothField gradient gaugeGroup gaugeField fieldDerivative IsCriticalPoint
  BlownUp)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ}

/-- The pair `(2 Φ, a)`, in which the library writes the Seiberg-Witten equations. -/
def doubledPair (x : MonopoleFloer.Field Y) (y : Y) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  ((2 : ℝ) • x.2 y, x.1 y)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The pair with the spinor doubled is smooth. -/
theorem contMDiff_doubledPair {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (doubledPair x) :=
  (((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2).prodMk_space hx.1

end FurtherProofs.MonopoleKnot
