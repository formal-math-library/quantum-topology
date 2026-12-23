/-
The model surface with the band attached is a compact connected smooth surface with edge.
-/
import Canon.Lemmas.Knot.CrossingBand.SurfaceSets
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Surface.TypeCompact

/-!
# The model surface with the band: charts, compactness, connectedness

Let `F` be an oriented surface in smoothing position with boundary the link `L`, and let `K` be
the link `L` with the standard smoothing in the standard ball replaced by the crossing of sign
`σ`.  The set `F ∪ crossingBand σ ∩ Skein.standardBall` is compact and connected; near its
points off `K` it is a smooth surface without boundary, and near the points of `K` a smooth
surface with boundary curve `K`.

The charts come from two open sets which cover the space: on the open cube of half-side `3` the
set is the band `crossingBand σ` and `K` is its edge, and off the closed cube of half-side `2`
the set is `F` and `K` is `L`.

## Main results

* `Knot.IsSmoothingPosition.isSurfaceAt_union_crossingBand`,
  `Knot.IsSmoothingPosition.isSurfaceWithEdgeAt_union_crossingBand`: the charts.
* `Knot.IsSeifertMatrix.IsOrientedSurface.isCompact_union_crossingBand`,
  `Knot.IsSmoothingPosition.isConnected_union_crossingBand`: compactness and connectedness.
-/

open scoped Manifold
open Set

namespace Knot

variable {n : ℕ} {σ : ℝ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin (n + 2)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {k : Fin (n + 1)} {a₁ a₂ c : ℝ}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Charts of the model surface off the link.**  Near each of its points off the link `K`, the
surface `F` with the band `crossingBand σ ∩ standardBall` attached is a smooth surface without
boundary. -/
theorem IsSmoothingPosition.isSurfaceAt_union_crossingBand (hσ : σ = 1 ∨ σ = -1)
    (hpos : IsSmoothingPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hK : IsCrossingOf σ L K k a₁ a₂ c) :
    ∀ p ∈ (F ∪ crossingBand σ ∩ Skein.standardBall) \ K.carrier,
      IsSurfaceAt (F ∪ crossingBand σ ∩ Skein.standardBall) p := by
  rintro p ⟨hp, hpK⟩
  by_cases hV : p ∈ ({p | ∀ k, |p k| ≤ 2}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  · -- off the closed cube of half-side `2` the surface is `F` and the link is `L`
    have h0 := hpos.union_crossingBand_inter_compl (σ := σ)
    have hpF : p ∈ F ∩ {p | ∀ k, |p k| ≤ 2}ᶜ := h0.subset ⟨hp, hV⟩
    have hpL : p ∉ L.carrier := fun hpL =>
      hpK ((hK.carrier_inter_compl hσ hpos).symm.subset ⟨hpL, hV⟩).1
    exact (hF.2.1 p ⟨hpF.1, hpL⟩).of_inter_eq isOpen_compl_closedCube hV h0.symm
  · -- in the open cube of half-side `3` the surface is the band and the link is its edge
    have hW := mem_openCube_of_notMem_compl hV
    have h0 := hpos.union_crossingBand_inter_cube (σ := σ)
    have hpB : p ∈ crossingBand σ ∩ {p | ∀ k, |p k| < 3} := h0.subset ⟨hp, hW⟩
    have hpe : p ∉ crossingEdge σ := fun hpe =>
      hpK (hK.carrier_inter_cube.symm.subset ⟨hpe, hW⟩).1
    exact (isSurfaceAt_crossingBand hσ hpB.1 hpe).of_inter_eq isOpen_openCube hW h0.symm

/-- **Charts of the model surface along the link.**  Near each point of the link `K`, the
surface `F` with the band `crossingBand σ ∩ standardBall` attached is a smooth surface with
boundary curve `K`. -/
theorem IsSmoothingPosition.isSurfaceWithEdgeAt_union_crossingBand (hσ : σ = 1 ∨ σ = -1)
    (hpos : IsSmoothingPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hK : IsCrossingOf σ L K k a₁ a₂ c) :
    ∀ p ∈ K.carrier,
      IsSurfaceWithEdgeAt (F ∪ crossingBand σ ∩ Skein.standardBall) K.carrier p := by
  intro p hpK
  by_cases hV : p ∈ ({p | ∀ k, |p k| ≤ 2}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  · -- off the closed cube of half-side `2` the surface is `F` and the link is `L`
    have h1 := hK.carrier_inter_compl hσ hpos
    have hpL : p ∈ L.carrier ∩ {p | ∀ k, |p k| ≤ 2}ᶜ := h1.subset ⟨hpK, hV⟩
    exact (hF.2.2.1 p hpL.1).of_inter_eq isOpen_compl_closedCube hV
      hpos.union_crossingBand_inter_compl.symm h1.symm
  · -- in the open cube of half-side `3` the surface is the band and the link is its edge
    have hW := mem_openCube_of_notMem_compl hV
    have h1 := hK.carrier_inter_cube
    have hpe : p ∈ crossingEdge σ ∩ {p | ∀ k, |p k| < 3} := h1.subset ⟨hpK, hW⟩
    exact (isSurfaceWithEdgeAt_crossingBand hσ hpe.1).of_inter_eq isOpen_openCube hW
      hpos.union_crossingBand_inter_cube.symm h1.symm

/-- The surface `F` with the band `crossingBand σ ∩ standardBall` attached is compact. -/
theorem IsSeifertMatrix.IsOrientedSurface.isCompact_union_crossingBand
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) (σ : ℝ) :
    IsCompact (F ∪ crossingBand σ ∩ Skein.standardBall) := by
  obtain ⟨g, hg⟩ := hF.1
  exact (isCompact_iff_compactSpace.2 (Surface.IsOfType.compactSpace hg)).union
    (isCompact_crossingBand_inter σ)

/-- The surface `F` in smoothing position with the band `crossingBand σ ∩ standardBall` attached
is connected: the band meets `F` in the corners. -/
theorem IsSmoothingPosition.isConnected_union_crossingBand (hσ : σ = 1 ∨ σ = -1)
    (hpos : IsSmoothingPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν) :
    IsConnected (F ∪ crossingBand σ ∩ Skein.standardBall) := by
  obtain ⟨g, hg⟩ := hF.1
  have hFc : IsConnected F :=
    isConnected_iff_connectedSpace.2 (Surface.IsOfType.connectedSpace hg)
  -- the point `(0, 2, 0)` of the corner region lies in both
  have hq : (!₂[0, 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ cornerRegion ∩ Skein.standardBall := by
    refine ⟨⟨by simp, ?_⟩, fun k => ?_⟩
    · rw [Skein.smoothAbs_eq_abs (by norm_num)]
      simp
    · fin_cases k <;> norm_num
  refine IsConnected.union ⟨_, ?_, cornerRegion_subset_crossingBand σ hq.1, hq.2⟩ hFc
    (isConnected_crossingBand_inter hσ)
  exact (hpos.surface.symm.subset hq).1

end Knot
