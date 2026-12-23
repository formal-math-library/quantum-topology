/-
The resolutions of a crossing of a smooth curve diagram, and the official resolutions of its points.
-/
import Canon.Bridge.Proofs.MarkedSkein.Images
import Canon.Bridge.Proofs.MarkedSkein.Relations
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CrossStraightening
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Lemmas.FurtherNotions.Bracelet.Chain
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.MarkedBar

/-!
# Resolutions of crossings

The proofs resolve a crossing of a smooth curve diagram in an oriented smooth window
(`Canon.MarkedSurface.CurveDiagram.IsResolution`).  The official resolution
(`MarkedSurface.IsResolution`) concerns the set of points of the diagram and uses topological
charts, in which the smoothed strands have corners.  For every diagram and every point the official
resolutions are the smooth ones, moved by isotopies of the marked surface that keep the diagram and
the crossing.

## Main results

* `Published2.Links.MarkedSurface.isCrossing_image_iff`;
* `Published2.Links.MarkedSurface.isResolution_image_iff`.
-/

open Set Topology
open Canon.MarkedSurface (CurveDiagram crossingCalculus)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} {D : CurveDiagram S} {p : S.carrier}

/-- Away from the crossings and the marked points a curve diagram is locally a line. -/
theorem planarAt_of_notMem_crossingPoints (hpD : p ∈ D.image) (hp : p ∉ S.marked)
    (hc : p ∉ D.crossingPoints) : MarkedSurface.PlanarAt D.image p {z | z.im = 0} := by
  induction hn : D.crossingPoints.ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    rcases D.crossingPoints.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact (D.planarAt_line_or_cross hpD hp).resolve_right fun h =>
        h.1 (D.crossingPoints_eq_empty_iff.1 h0)
    · -- resolving another crossing does not change the diagram near the point
      obtain ⟨U, V, hU, hV, hxU, hpV, hUV⟩ := t2_separation fun e : x = p => hc (e ▸ hx)
      obtain ⟨φ, DA, DB, h, rfl, hφ⟩ :=
        (crossingCalculus S).exists_resolution_at hx (hU.mem_nhds hxU)
      have hd : Disjoint V (φ '' Canon.MarkedSurface.modelSquare) :=
        hUV.symm.mono_right ((image_subset_range _ _).trans hφ)
      have hcA := ((crossingCalculus S).crossingPoints_resolution h hx).1
      refine (ih _ ?_ ?_ (fun h => hc (hcA.subset h).1) rfl).of_inter_eq hV hpV
        (h.image_left_inter hd)
      · rw [← hn, ← ((crossingCalculus S).ncard_resolution h hx).1]
        exact Nat.lt_succ_self _
      · exact ((h.image_left_inter hd).superset ⟨hpD, hpV⟩).1

/-- The official resolutions are resolutions of a crossing. -/
theorem isCrossing_of_isResolution {X : Type*} [TopologicalSpace X] {M K K₁ K₂ : Set X} {x : X}
    (h : MarkedSurface.IsResolution M K x K₁ K₂) : MarkedSurface.IsCrossing M K x := by
  obtain ⟨e, hx, h0, -, hM, hK, -⟩ := h
  refine ⟨((MarkedSurface.image_inter_source_eq_iff e).1 hK x hx).2 (.inl (by rw [h0]; rfl)),
    fun hm => ?_, e, hx, h0, hK⟩
  have := hM x ⟨hx, hm⟩
  rw [h0] at this
  norm_num at this

/-- The crossings of a smooth curve diagram are the official crossings of its points. -/
theorem isCrossing_image_iff : MarkedSurface.IsCrossing (S.marked : Set S.carrier) D.image p ↔
    p ∈ D.crossingPoints := by
  refine ⟨fun ⟨hpD, hp, h⟩ => by_contra fun hc =>
    (planarAt_of_notMem_crossingPoints hpD hp hc).not_cross h, fun h => ?_⟩
  obtain ⟨φ, DA, DB, hφ, rfl, -⟩ := (crossingCalculus S).exists_resolution_at h Filter.univ_mem
  exact isCrossing_of_isResolution hφ.image_isResolution

/-- **Resolutions.**  The official resolutions of a crossing of the points of a smooth curve diagram
`D` are the smooth resolutions of `D` at that crossing, moved by isotopies which fix the marked
points and end at a homeomorphism that keeps `D` and the crossing. -/
theorem isResolution_image_iff {K₁ K₂ : Set S.carrier} :
    MarkedSurface.IsResolution (S.marked : Set S.carrier) D.image p K₁ K₂ ↔
      ∃ φ DA DB, CurveDiagram.IsResolution φ D DA DB ∧ φ 0 = p ∧
        IsPairIsotopic (S.marked : Set S.carrier) D.image p DA.image DB.image K₁ K₂ := by
  constructor
  · intro h
    obtain ⟨φ, DA, DB, hφ, rfl, -⟩ := (crossingCalculus S).exists_resolution_at
      (isCrossing_image_iff.1 (isCrossing_of_isResolution h)) Filter.univ_mem
    rcases isPairIsotopic_or S.marked.finite_toSet.isClosed
      (FurtherNotions.Bracelet.isResolution_swap hφ.image_isResolution) h with h1 | h1
    · exact ⟨φ, DA, DB, hφ, rfl, h1⟩
    · obtain ⟨g, hc, h0, hM, hp, hD, hA, hB⟩ := h1
      exact ⟨_, DB, DA, hφ.comp_quarterTurn, congrArg φ (map_zero _), g, hc, h0, hM, hp, hD, hB, hA⟩
  · rintro ⟨φ, DA, DB, hφ, rfl, h, -, -, hM, hp, hD, rfl, rfl⟩
    have h1 := (FurtherNotions.Bracelet.isResolution_swap hφ.image_isResolution).image (h 1)
    have hM' : h 1 '' (S.marked : Set S.carrier) = S.marked :=
      (image_congr fun x hx => hM 1 x hx).trans (image_id' _)
    rwa [hM', hp, hD] at h1

end Published2.Links.MarkedSurface
