/-
A planar handlebody with one coloured point is a site for an edge round a new hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopAdded

/-!
# The site of the coloured point

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_isArchSite`: the graph of a planar
  handlebody with one coloured point can be continued beyond the rim at this point.
-/

open scoped Manifold ContDiff
open BordismB WRT Set

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : Skein.StripGraph F nV nE}
  {S E : ExtendedSurface} {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}
  {X : ℝ × ℝ → F}

/-- **The site of the coloured point.** In a chart at the rim in which the only banded point of a
planar handlebody is the segment `|x - 3| ≤ 3/2`, the graph can be continued beyond the rim. -/
theorem IsFlatPresentation.exists_isArchSite (hκ : IsFlatPresentation G o point P H κ)
    (hP : P.count = 1) (i : Fin P.count) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hX : IsRimChart ρ X)
    (hXP : ∀ t ∈ Icc (-1 : ℝ) 1, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0,
      P.interval i t)) = (X (3 + 3 / 2 * t, 4), 0)) :
    ∃ h ∈ G.pointEnds, IsArchSite G h ρ X := by
  obtain ⟨h, hh, -, ε, hε, he⟩ := hκ.ends i
  refine ⟨h, hh, hX, hκ.card_halfEdges_eq_one_iff hP hh, fun x hx => ?_,
    ⟨ε, hε, fun t ht => congrArg Prod.fst ((hXP t ht).symm.trans (he t ht))⟩, fun x hx => ?_⟩
  · obtain ⟨y, hy, -⟩ := hκ.inside x hx
    have h1 : (κ y).2 ^ 2 ≤ ρ (κ y).1 := hr.subset (mem_range_self y)
    simpa [hy] using h1
  · obtain ⟨y, hy, hb⟩ := hκ.inside _ hx
    have h1 : y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
      rw [← ModelWithCorners.compl_interior]
      intro h2
      have h3 := (isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
        y).1 h2
      simp [hy, hX.eq_zero] at h3
    obtain ⟨j, t, ht, rfl⟩ := hb h1
    obtain rfl : j = i := Fin.ext (by omega)
    have h2 := hX.injective (congrArg Prod.fst (hy.symm.trans (hXP t ht)))
    obtain rfl : x = 3 + 3 / 2 * t := congrArg Prod.fst h2
    rw [add_sub_cancel_left, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end FurtherTheorems.GraphLikeBasis
