/-
A disc region with corners at different crossings is a polygon.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CellsFaceDisc

/-!
# Regions that are polygons

Let a region of two families of curves be an open disc and have at most one corner at each crossing.
Its closure is a closed disc without curves inside, and the mean of its characteristic function at a
crossing is a quarter at its corners and zero elsewhere.

## Main results

* `FurtherProofs.TautFoliation.nonempty_homeomorph_closure_regionOf`
* `FurtherProofs.TautFoliation.interior_closure_regionOf_subset`
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
  FloerAnalysis.Cells.CurvePair

namespace FurtherProofs.TautFoliation

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {P : CurvePair S d} {e : P.Dart} (hR : Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1))
  (hinj : ∀ a b : P.Dart, P.cornerRegion a = P.cornerRegion e →
    P.cornerRegion b = P.cornerRegion e → a.1 = b.1 → a = b)
include hR hinj

omit [CompactSpace S] hR in
theorem injOn_face : (P.face e).InjOn Prod.fst := fun _ ha _ hb h =>
  hinj _ _ (P.cornerRegion_eq_of_mem_face ha) (P.cornerRegion_eq_of_mem_face hb) h

/-- The closure of the region is a closed disc. -/
theorem nonempty_homeomorph_closure_regionOf [PreconnectedSpace S] :
    Nonempty (closure (P.cornerRegion e) ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨Φ, hc, hi, -, himg, -⟩ := exists_faceDisc hR (injOn_face hinj)
  rw [← himg]
  have hb := hi.bijOn_image
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := hb.equiv Φ)
    (hc.mapsToRestrict hb.mapsTo)).symm⟩

/-- No curve enters the closure of the region. -/
theorem interior_closure_regionOf_subset : interior (closure (P.cornerRegion e)) ⊆ P.off := by
  -- another region does not come near
  have key : ∀ {q r : S}, r ∈ P.off → P.regionOf r ≠ P.cornerRegion e →
      q ∈ closure (P.regionOf r) → q ∉ interior (closure (P.cornerRegion e)) := by
    intro q r hr hne hq hqi
    obtain ⟨s, hs, hsr⟩ := mem_closure_iff.1 hq _ isOpen_interior hqi
    obtain ⟨t, ht, hte⟩ := mem_closure_iff.1 (interior_subset hs) _ (P.isOpen_regionOf r) hsr
    exact hne ((connectedComponentIn_eq ht).trans (connectedComponentIn_eq hte).symm)
  intro q hq
  by_contra hoff
  by_cases hc : q ∈ P.crossings
  · obtain ⟨j, hj⟩ : ∃ j, P.cornerRegion (⟨q, hc⟩, j) ≠ P.cornerRegion e := by
      by_contra! h
      have := congrArg Prod.snd (hinj (⟨q, hc⟩, 0) (⟨q, hc⟩, 1) (h 0) (h 1) rfl)
      exact absurd this (show ¬(0 : ZMod 4) = 1 by decide)
    exact key (P.cornerPoint_mem_off _) hj (P.mem_closure_cornerRegion (⟨q, hc⟩, j)) hq
  · obtain ⟨c, hyc⟩ : ∃ c, q ∈ P.union c := by
      rw [P.mem_off_iff, not_forall] at hoff
      exact hoff.imp fun _ => not_not.1
    obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hyc
    have hfr : P.path c i θ ∈ frontier (P.cornerRegion e) := by
      have ho : IsOpen (P.cornerRegion e) := P.isOpen_regionOf _
      rw [ho.frontier_eq]
      exact ⟨interior_subset hq, fun h => hoff (connectedComponentIn_subset _ _ h)⟩
    obtain ⟨v, hv, -⟩ := P.exists_side_of_mem_frontier hR hc hfr
    have hne := P.side_not_ne hR (injOn_face hinj) hc hv
    obtain ⟨χ, -, -, -, hhalf⟩ := P.exists_halves hc
    have hz : ((sgn (!v) / 2 : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 ∧
        0 < sgn (!v) * (((sgn (!v) / 2 : ℝ) : ℂ) * Complex.I).im := by
      cases v <;> simp <;> norm_num
    obtain ⟨hr, hside⟩ := hhalf _ _ hz.1 hz.2
    refine key hr (hside ▸ hne) (mem_closure_of_tendsto (P.tendsto_sidePoint c i θ (!v)) ?_) hq
    have hmem := mem_connectedComponentIn hr
    change _ ∈ P.regionOf _ at hmem
    rw [hside] at hmem
    exact hmem.2

end FurtherProofs.TautFoliation

end
