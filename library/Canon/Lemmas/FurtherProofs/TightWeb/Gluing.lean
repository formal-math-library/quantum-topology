/-
Two vertices of a web are removed and the spheres round them glued.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.Basic

/-!
# Gluing the spheres round two vertices

From a 3-manifold with a web the balls round two vertices are removed and the spheres round them
are glued, so that the ends of the edges match.  The new manifold is the image of the outside of
two smaller balls under a local diffeomorphism that identifies the shells round them.

## Main definitions

* `FurtherProofs.TightWeb.turn`: the map that identifies the shells.
* `FurtherProofs.TightWeb.IsGluing`: the new manifold and its web.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The inversion in the unit sphere, followed by a linear isometry. -/
def turn (A : Space ≃ₗᵢ[ℝ] Space) (x : Space) : Space := (‖x‖ ^ 2)⁻¹ • A x

/-- The outside of the two balls of radius one half. -/
def outside {N : Type*} (b : Bool → Space → N) : Set N := (⋃ s, b s '' closedBall 0 (1 / 2))ᶜ

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N] [TopologicalSpace N']
  [ChartedSpace Space N']

/-- The manifold `N'` with the web `K'` comes from `N` with `K` by removing the balls round the two
vertices at the centres of the cone charts `b` and gluing the spheres round them. -/
structure IsGluing (K V : Set N) (K' V' : Set N') (b : Bool → Space → N) (A : Space ≃ₗᵢ[ℝ] Space)
    (q : N → N') : Prop where
  isConeChart : ∀ s, IsConeChart K V (b s)
  disjoint : Disjoint (range (b false)) (range (b true))
  image_tripod : A '' tripod = tripod
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ q (outside b)
  image_outside : q '' outside b = univ
  /-- The shells of radii between one half and two are identified. -/
  eq_iff : ∀ x ∈ outside b, ∀ y ∈ outside b, q x = q y ↔ x = y ∨
    ∃ z, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 ∧ (x = b false z ∧ y = b true (turn A z) ∨
      y = b false z ∧ x = b true (turn A z))
  mem_web : ∀ x ∈ outside b, q x ∈ K' ↔ x ∈ K
  mem_vertices : ∀ x ∈ outside b, q x ∈ V' ↔ x ∈ V

end FurtherProofs.TightWeb
