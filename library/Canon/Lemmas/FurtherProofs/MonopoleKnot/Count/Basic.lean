/-
The Seiberg-Witten equations as an equation of gauge theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Stretch

/-!
# Monopoles of a spin-c structure

The Seiberg-Witten equations, for all metrics, are an equation of gauge theory in the sense of
`FurtherProofs.InstantonKnot.Theory`.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.theory`: the Seiberg-Witten equations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A shortcut: in files which know much of Mathlib this instance is hard to find. -/
instance : ContinuousSMul ℝ PairSpace := IsBoundedSMul.continuousSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A pair in the frames of another metric. -/
def stretchPair (G : T.Stretch) (u : M → PairSpace) (x : M) : PairSpace :=
  toLp 2 (G.components (fun y => (u y).fst) x, (u x).snd)

/-- The Seiberg-Witten equations for bounded pairs. -/
@[simps]
def SpincBundle.theory [CompleteSpace E] (S : SpincBundle T) : Theory T PairSpace PairSpace where
  IsField u := S.pairs.IsSmooth u ∧ ∃ C, ∀ x, ‖u x‖ ≤ C
  IsGaugeEquivalent := IsGaugeEquivalent T
  equivalence := equivalence_isGaugeEquivalent T
  equation G u := (S.stretch G).equation (stretchPair G u)
  fixing G u v := fixing (T.stretch G) (stretchPair G u) (stretchPair G v)
  bundle := S.pairs
  inclusion := .id

end FurtherProofs.MonopoleKnot
