/-
Heights along the lines of a flow atlas, up to smooth functions of the leaf coordinates.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowAtlas

/-!
# Heights above the leaves

The lines of a flow atlas carry no length.  A length is chosen that is smooth along the leaves; the
height of a point above a leaf is the length of the line between them.  The heights above two leaves
differ by a smooth function of the leaf coordinates, so the leaf coordinates and the heights are the
charts of a smooth structure.

## Main definitions

* `FurtherProofs.TautFoliation.IsHeight S f`: the function `f y` is a height above the leaf
  through `y`.
-/

open Set Topology.Pseudogroup
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M]

/-- For each point `y`, the function `f y` is, near `y`, a *height* above the leaf through `y`. -/
structure IsHeight (S : Set (OpenPartialHomeomorph M (Plane × Line))) (f : M → M → ℝ) : Prop where
  /-- The heights are continuous. -/
  continuousAt : ∀ y, ∀ᶠ x in 𝓝 y, ContinuousAt (f y) x
  /-- The height above a leaf vanishes on this leaf. -/
  eq_zero : ∀ φ ∈ S, ∀ y ∈ φ.source, ∀ᶠ x in 𝓝 y, (φ x).2 = (φ y).2 → f y x = 0
  /-- The heights rise along the lines. -/
  lt : ∀ φ ∈ S, ∀ y ∈ φ.source, ∃ U ∈ 𝓝 y, ∀ x ∈ U, ∀ x' ∈ U, (φ x).1 = (φ x').1 →
    (φ x).2 0 < (φ x').2 0 → f y x < f y x'
  /-- The heights above two leaves differ by a smooth function of the leaf coordinates.  The
  differential of this function depends on the second leaf in a Lipschitz way. -/
  exists_eq_add : ∀ φ ∈ S, ∀ y ∈ φ.source, ∃ (c : M → Plane → ℝ) (K : ℝ), ∃ U ∈ 𝓝 y,
    (∀ x ∈ U, ContDiffAt ℝ ∞ (c x) (φ x).1 ∧ ∀ᶠ x' in 𝓝 x, f y x' = c x (φ x').1 + f x x') ∧
    ∀ x ∈ U, ∀ x' ∈ U, ‖fderiv ℝ (c x) (φ x).1 - fderiv ℝ (c x') (φ x').1‖ ≤
      K * (‖(φ x).1 - (φ x').1‖ + |f y x - f y x'|)

end FurtherProofs.TautFoliation
