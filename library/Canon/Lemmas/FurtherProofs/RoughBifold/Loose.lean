/-
Orbifolds with the angle `π` along a web, up to homeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.RoughBifold.Recharted
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold

/-!
# Orbifolds of a web which are not smooth along it

A bifold atlas is smooth off the web only.  Near an edge it is the quotient of space by a half turn,
and near a vertex the quotient by the even sign changes, up to a homeomorphism.

## Main definitions

* `FurtherProofs.RoughBifold.IsLooseBifold K V`: the orbifolds.
* `FurtherProofs.RoughBifold.IsEdgeChart K e x`: charts in which the orbifold is folded at `x`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.RoughBifold

open Orbifold Orbifold.OrbifoldSpace TightWeb WebHomology

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N]

/-- Up to a homeomorphism which is smooth off the web `K`, the orbifold is the manifold `N` with the
angle `π` along the edges of the web, and its local groups at the vertices `V` have four
elements. -/
structure IsLooseBifold (K V : Set N) : Prop where
  isLocalDiffeomorphAt {y : Cover (𝓡 3) N} : proj y ∉ K → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ proj y
  exists_edge {y : Cover (𝓡 3) N} : proj y ∈ K \ V → ∃ f : ℝ × ℂ → Cover (𝓡 3) N, f 0 = y ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f 0 ∧ (∀ᶠ p in 𝓝 0, proj (f p) ∈ K ↔ p.2 = 0) ∧
      ∀ᶠ p : (ℝ × ℂ) × ℝ × ℂ in 𝓝 0, proj (f p.1) = proj (f p.2) ↔
        p.1.1 = p.2.1 ∧ p.1.2 ^ 2 = p.2.2 ^ 2
  exists_vertex {y : Cover (𝓡 3) N} : proj y ∈ V → ∃ f : Space → Cover (𝓡 3) N, f 0 = y ∧
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧ (∀ᶠ v in 𝓝 0, proj (f v) ∈ K ↔ vertexMap v ∈ tripod) ∧
      ∀ᶠ p : Space × Space in 𝓝 0, proj (f p.1) = proj (f p.2) ↔ vertexMap p.1 = vertexMap p.2

/-- Near the point `x` the map `e` is a homeomorphism, smooth off `K`, in which the orbifold is
folded along a line. -/
structure IsEdgeChart (K : Set N) (e : N → Space) (x : N) : Prop where
  isOffChart : IsOffChart K e x
  exists_fold : ∃ (f : ℝ × ℂ → Cover (𝓡 3) N) (g : ℝ × ℂ → Space), proj (f 0) = x ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g 0 ∧
      ∀ᶠ p in 𝓝 0, e (proj (f p)) = g (p.1, p.2 ^ 2)

end FurtherProofs.RoughBifold
