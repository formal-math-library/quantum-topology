/-
A planar handlebody with one more handle is a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Arch
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PuncturedHandlebody

/-!
# The planar handlebody with one more handle

A planar handlebody with one coloured point, continued beyond this point round a new hole, is a
planar handlebody without coloured points, and its graph has one more loop.

## Main results

* `FurtherTheorems.GraphLikeBasis.Arch.exists_isFlatPresentation`
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F F' : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] {nV nE : ℕ}
  {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool}

/-- A loop at the only univalent vertex leaves none. -/
theorem IsLoopAdded.pointEnds_eq_empty {G' : Skein.StripGraph F' nV (nE + 1)}
    (hl : IsLoopAdded G h G') : G'.pointEnds = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun x _ hx => ?_
  by_cases hv : G'.ends x.1 x.2 = G.ends h.1 h.2
  · rw [hv, hl.card_halfEdges_self] at hx
    omega
  · rw [hl.halfEdges_of_ne hv, Finset.card_map] at hx
    exact hv ((hl.card_eq_one_iff _).1 hx)

/-- **One more handle.**  A planar handlebody with one more handle beyond a coloured point, the only
one, is a planar handlebody round the graph with one more loop, for every gluing of the handle. -/
theorem Arch.exists_isFlatPresentation [T2Space F] [IsManifold (𝓡 2) ∞ F] {g : ℕ}
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g))) {S E : ExtendedSurface}
    {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
    {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
    (hκ : IsFlatPresentation G o point P H κ) {i : Fin P.count} {ρ : F → ℝ} (a : Arch o P i ρ κ)
    (hs : IsArchSite G h ρ a.plane) {Y : ExtendedBordismB E a.surface}
    {j₁ : H.toBordismB.carrier → Y.toBordismB.carrier}
    {j₂ : a.inner.toBordismB.carrier → Y.toBordismB.carrier} (hj : H.IsGluing a.inner Y j₁ j₂) :
    ∃ κ' : Y.toBordismB.carrier → punctured (a.plane (3, 0)) × ℝ,
      (∀ w, (((κ' (j₁ w)).1 : F), (κ' (j₁ w)).2) = κ w) ∧
      (∀ w, (((κ' (j₂ w)).1 : F), (κ' (j₂ w)).2) = a.outside (a.left w)) ∧
      IsFlatPresentation (holeGraph hs) (o.restrictOpens _) (fun _ => 0) (.empty a.surface) Y κ' ∧
      Nonempty (Y.toBordismB.carrier ≃ₜ Manifold3.handlebody (g + 1)) := by
  obtain ⟨ν, hν, hi, ho, hr, h1, h2⟩ := a.isOuterCylinder.exists_map hκ.contMDiff hκ.injective
    hκ.preserves a.isGluing.1 a.contMDiff_left a.preserves_left a.level_left_lt hj.1
  obtain ⟨κ', hκ', hY, hG⟩ := exists_puncturedHandlebody o hF a.contMDiff_den a.contMDiff_num
    a.den_pos a.den_centre a.num_centre a.isCompact a.mfderiv_ne_zero Y hν hi ho
    (hr.trans a.range_union.symm)
  refine ⟨κ', fun w => (Prod.ext (hκ' _).1 (hκ' _).2).trans (h1 w),
    fun w => (Prod.ext (hκ' _).1 (hκ' _).2).trans (h2 w),
    hG _ _ (isLoopAdded_holeGraph hs).pointEnds_eq_empty fun x hx => ?_, hY⟩
  rcases exists_of_mem_pointSurface_holeGraph hs hx with hx | ⟨p, hp, h3, h4⟩
  · exact a.num_pos (hs.nonneg _ hx)
  · exact hp ▸ a.num_plane_pos p h3 (le_trans (by norm_num) h4)

end FurtherTheorems.GraphLikeBasis
