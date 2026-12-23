/-
A function with non-zero angular form along a map has non-zero angular form.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals.Basic
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse

/-!
# Dual functions on the closed manifold: basic lemmas

The surface `b = -1` of the torus piece is the regular fibre over `1` of a function to the circle
that is `-1` far from the shell, and a function to the circle on the exterior that depends only on
the direction in the shell extends over the piece as a function of the first coordinate.

## Main results

* `GaugeAnalysis.KnotClosure.angularForm_comp_ne_zero`: Along a map with surjective differential a
  non-zero angular form stays non-zero.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace GaugeAnalysis.KnotClosure

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- Along a map with surjective differential a non-zero angular form stays non-zero. -/
theorem angularForm_comp_ne_zero {F : N' → ℂ} {f : N → N'} {x : N}
    (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F (f x)) (hf : MDifferentiableAt I I' f x)
    (hs : Surjective (mfderiv I I' f x)) (h0 : Manifold.angularForm I' F (f x) ≠ 0) :
    Manifold.angularForm I (F ∘ f) x ≠ 0 := by
  intro h
  refine h0 ?_
  ext v
  obtain ⟨u, hu⟩ := hs (v 0)
  rw [show v = fun _ => v 0 from funext fun i => by rw [Fin.eq_zero i], ← hu,
    ← angularForm_comp hF hf u, h]
  rfl

end Angular

end GaugeAnalysis.KnotClosure

end
