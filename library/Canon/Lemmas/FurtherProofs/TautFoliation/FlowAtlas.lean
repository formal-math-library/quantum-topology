/-
Atlases of a foliation in which the lines across the leaves fit together, and loops in its leaves.
-/
import Canon.Topology.Pseudogroup.CodimensionFoliation
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.NhdsSet

/-!
# Flow atlases

A smooth flow across a foliation of a three-manifold gives charts in which both the leaves and the
flow lines are straight.  Their changes are products: of a diffeomorphism between pieces of the
local spaces of flow lines, which are surfaces, and of an increasing map between the local spaces
of leaves, about which nothing else is known.

## Main definitions

* `FurtherProofs.TautFoliation.IsFlowAtlas F S`: the charts in `S` are of this kind.
* `FurtherProofs.TautFoliation.IsLeafLoop S γ`: the curve `γ` is an embedded loop in a leaf.
* `FurtherProofs.TautFoliation.MovesNear S K γ`: the holonomy along `γ` moves points of `K`
  arbitrarily near `γ`.
-/

open Set Topology.Pseudogroup
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The leaf directions in the charts of a foliation of a three-manifold. -/
abbrev Plane := EuclideanSpace ℝ (Fin (3 - 1))

/-- The transverse direction in the charts of a foliation of codimension one. -/
abbrev Line := EuclideanSpace ℝ (Fin 1)

variable {M : Type*} [TopologicalSpace M]

/-- A *flow atlas* of the foliation `F`: charts of `F` onto boxes that cover the space, whose
changes are locally products of an orientation preserving diffeomorphism of the plane and an
increasing map of the line. -/
structure IsFlowAtlas (F : CodimensionFoliation 3 1 M)
    (S : Set (OpenPartialHomeomorph M (Plane × Line))) : Prop where
  /-- The charts are charts of the foliation. -/
  subset : S ⊆ F.charts
  /-- The charts cover the space. -/
  exists_mem_source : ∀ x, ∃ φ ∈ S, x ∈ φ.source
  /-- The images of the charts are boxes. -/
  target_eq : ∀ φ ∈ S, ∃ a b, ∃ r > 0, φ.target = Metric.ball a r ×ˢ Metric.ball b r
  /-- The changes of charts are products. -/
  eventually_eq : ∀ φ ∈ S, ∀ ψ ∈ S, ∀ z ∈ (φ.symm.trans ψ).source, ∃ (τ : Plane → Plane)
    (g : Line → Line), ContDiffAt ℝ ∞ τ z.1 ∧ 0 < (fderiv ℝ τ z.1).det ∧
    (∃ U ∈ 𝓝 z.2, ∀ s ∈ U, ∀ t ∈ U, s 0 < t 0 → g s 0 < g t 0) ∧
    ∀ᶠ p in 𝓝 z, φ.symm.trans ψ p = (τ p.1, g p.2)

/-- A *leaf loop*: an embedded closed curve in a leaf, smooth in the leaf coordinates. -/
structure IsLeafLoop (S : Set (OpenPartialHomeomorph M (Plane × Line))) (γ : ℝ → M) : Prop where
  /-- The curve is closed. -/
  periodic : Function.Periodic γ 1
  /-- The curve is simple. -/
  injOn : InjOn γ (Ico 0 1)
  /-- The curve is in a leaf, and immersed. -/
  exists_chart : ∀ t, ∃ φ ∈ S, (∀ᶠ s in 𝓝 t, γ s ∈ φ.source ∧ (φ (γ s)).2 = (φ (γ t)).2) ∧
    ContDiffAt ℝ ∞ (fun s => (φ (γ s)).1) t ∧ deriv (fun s => (φ (γ s)).1) t ≠ 0

/-- The path `Γ` runs in a leaf above or below the path `γ`, and the segments between the two are
so short that their points are `V`-near to `γ`. -/
def IsParallelPath (S : Set (OpenPartialHomeomorph M (Plane × Line))) (V : Set (M × M))
    (γ Γ : ℝ → M) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ φ ∈ S, ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ φ.source ∧ Γ s ∈ φ.source ∧
    (φ (Γ s)).1 = (φ (γ s)).1 ∧ (φ (Γ s)).2 = (φ (Γ t)).2 ∧
    ∀ r ∈ segment ℝ (φ (γ s)).2 (φ (Γ s)).2, (γ s, φ.symm ((φ (γ s)).1, r)) ∈ V

/-- The holonomy along the loop `γ` moves points of `K` arbitrarily near the loop. -/
def MovesNear (S : Set (OpenPartialHomeomorph M (Plane × Line))) (K : Set M) (γ : ℝ → M) : Prop :=
  ∀ V ∈ 𝓝ˢ (diagonal M), ∃ Γ, IsParallelPath S V γ Γ ∧ Γ 0 ∈ K ∧ Γ 1 ≠ Γ 0

end FurtherProofs.TautFoliation
