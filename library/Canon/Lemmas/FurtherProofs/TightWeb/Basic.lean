/-
Webs that no sphere crosses once, and off which spheres bound balls.
-/
import Canon.Lemmas.Port.Manifold.Chartwise.LevelSphere
import Canon.Lemmas.FurtherProofs.TightWeb.Web

/-!
# Tight sets in a 3-manifold

A set `K` with some marked points `V` in a smooth 3-manifold is tight when every smooth sphere off
`K` bounds a ball off `K` and no smooth sphere crosses `K` in a single point off `V`.  For a web
in the 3-sphere with its vertices this says that the web is not split and has no embedded bridge.

## Main definitions

* `FurtherProofs.TightWeb.CrossesAt`: a curve crosses a surface at a point.
* `FurtherProofs.TightWeb.AreTransverseAt`: two surfaces are transverse at a point.
* `FurtherProofs.TightWeb.MeetsOnce`: a surface is off a curve or crosses it once.
* `FurtherProofs.TightWeb.IsTight`: tight sets.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- In a chart at the point `x` the set `K` is a line and the set `Z` is a plane across it. -/
def CrossesAt (K Z : Set N) (x : N) : Prop :=
  ∃ φ : OpenPartialHomeomorph N Space, x ∈ φ.source ∧ φ x = 0 ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.source, (y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧ (y ∈ Z ↔ φ y 0 = 0)

/-- In a chart at the point `x` the sets `S` and `Z` are two coordinate planes. -/
def AreTransverseAt (S Z : Set N) (x : N) : Prop :=
  ∃ φ : OpenPartialHomeomorph N Space, x ∈ φ.source ∧ φ x = 0 ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
    ∀ y ∈ φ.source, (y ∈ S ↔ φ y 0 = 0) ∧ (y ∈ Z ↔ φ y 1 = 0)

/-- The set `Z` is disjoint from `K`, or crosses it in a single point, which is not in `V`. -/
def MeetsOnce (K V Z : Set N) : Prop :=
  Disjoint Z K ∨ ∃ x ∉ V, Z ∩ K = {x} ∧ CrossesAt K Z x

/-- Smooth spheres off `K` bound balls off `K`, and no smooth sphere crosses `K` in a single point
off `V`. -/
structure IsTight (K V : Set N) : Prop where
  /-- Spheres bound balls. -/
  boundsSmoothBallIn : ∀ Z, Port.IsLevelSphere Z → Disjoint Z K → Port.BoundsSmoothBallIn Kᶜ Z
  /-- There is no sphere with a single crossing. -/
  not_crossesAt : ∀ Z, Port.IsLevelSphere Z → ∀ x ∉ V, Z ∩ K = {x} → ¬ CrossesAt K Z x

end FurtherProofs.TightWeb
