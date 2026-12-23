/-
Graph-like vectors exist.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatExists
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.HalfStick

/-!
# The existence of graph-like vectors

A small colouring of a lollipop tree in a planar handlebody has the flat vectors of which its
graph-like vector is a combination.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isFlatVector_halfStickColouring`: the flat vectors.
* `FurtherTheorems.GraphLikeBasis.exists_isFlatGraphVector`: the graph-like vector.
-/

open scoped Manifold ContDiff
open BordismB WRT Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {nV nE g : ℕ} {G : StripGraph F nV nE}
  {loop : Fin g → Fin nE} {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {point : Fin nV → ℕ}
  {σ : Fin nE → ℕ} (hG : IsGraphLikeTree G loop) (hκ : IsFlatPresentation G o point P H κ)
  (hσ : σ ∈ lollipopColourings G loop p point)
include hG hκ hσ

/-- The flat vectors of a small colouring exist. -/
theorem exists_isFlatVector_halfStickColouring (A : ℂˣ)
    (D : ∀ e, TemperleyLiebB.Diagram (halfStickColouring G loop σ e)
      (halfStickColouring G loop σ e)) {n : Fin g → ℕ} (s : Finset (Σ i, Fin (n i))) :
    ∃ w : PointStateSpace p A P, IsFlatVector G loop H κ (halfStickColouring G loop σ) D s w :=
  exists_isFlatVector hκ (fun i => (hG.loops.2 i true).symm)
    (fun _ hh => halfStickColouring_eq_point hG hσ hh)
    (fun _ hv => (halfStickColouring_admissible hG hσ hv).1)
    (fun _ hv => (halfStickColouring_admissible hG hσ hv).2) D s p A

/-- **The graph-like vector of a small colouring exists.** -/
theorem exists_isFlatGraphVector (A : ℂˣ) :
    ∃ v : PointStateSpace p A P, IsFlatGraphVector G loop H κ σ v := by
  choose w hw using fun D s => exists_isFlatVector_halfStickColouring hG hκ hσ A D
    (n := loopExponent G loop σ) s
  exact ⟨_, w, hw, rfl⟩

end FurtherTheorems.GraphLikeBasis
