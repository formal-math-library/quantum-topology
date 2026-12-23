/-
A surface without boundary has no crossing of a curve with its boundary.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Corners on a surface without boundary

The corners of a region lie at the crossings of the two families of curves and where a curve ends
on the boundary of the surface.  A surface with charts in the plane has no boundary, by invariance
of domain, so there only the crossings count.

## Main results

* `FurtherNotions.not_isBoundaryCrossing`: there is no crossing with the boundary.
* `FurtherNotions.cornerCount_eq_ncard_crossings`: the corners are those at the crossings.
-/

open Set Module FloerAnalysis

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A chart in the half-plane takes a point that has a chart in the plane off the boundary. -/
theorem pos_of_mem_target (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2))
    {v : EuclideanHalfSpace 2} (hv : v ∈ c.target) : 0 < v.val 0 := by
  set e := chartAt ℂ (c.symm v)
  set V := e.target ∩ e.symm ⁻¹' c.source
  have hcont : ContinuousOn (fun z => (c (e.symm z)).val) V :=
    continuous_subtype_val.comp_continuousOn (c.continuousOn.comp
      (e.continuousOn_symm.mono inter_subset_left) fun z hz => hz.2)
  have hinj : InjOn (fun z => (c (e.symm z)).val) V := fun z hz w hw h =>
    e.symm.injOn hz.1 hw.1 (c.injOn hz.2 hw.2 (Subtype.ext h))
  have hopen := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex finrank_euclideanSpace_fin
    (e.isOpen_inter_preimage_symm c.open_source) hcont hinj
  have hmem : v.val ∈ (fun z => (c (e.symm z)).val) '' V := by
    refine ⟨e (c.symm v), ⟨e.map_source (mem_chart_source ℂ _), ?_⟩, ?_⟩
    · rw [mem_preimage, e.left_inv (mem_chart_source ℂ _)]
      exact c.map_target hv
    · show (c (e.symm (e (c.symm v)))).val = v.val
      rw [e.left_inv (mem_chart_source ℂ _), c.right_inv hv]
  have hint : v.val ∈ interior {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0} :=
    interior_maximal (by rintro _ ⟨z, -, rfl⟩; exact (c (e.symm z)).2) hopen hmem
  rwa [interior_halfSpace] at hint

/-- **A surface without boundary has no crossing with the boundary.** -/
theorem not_isBoundaryCrossing {d : ℕ} (a b : Fin d → Set S) (p : S) :
    ¬ IsBoundaryCrossing a b p := by
  rintro ⟨c, ht, -, -⟩
  refine lt_irrefl (0 : ℝ) (pos_of_mem_target c (v := 0) ?_)
  rw [ht]
  show ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1
  simp

/-- **On a surface without boundary the corners of a set are the quarters at the crossings of the
two families whose middle lies in it.** -/
theorem cornerCount_eq_ncard_crossings {d : ℕ} (a b : Fin d → Set S) (R : Set S) :
    cornerCount a b R = Set.ncard {e : {p : S // IsCrossing a b p} × ZMod 4 |
      quadrantPoint (crossingChart e.1.2) e.2 ∈ R} := by
  have : IsEmpty {p : S // IsBoundaryCrossing a b p} :=
    ⟨fun p => not_isBoundaryCrossing a b p.1 p.2⟩
  rw [cornerCount, eq_empty_of_isEmpty {e : {p : S // IsBoundaryCrossing a b p} × Fin 2 |
    boundaryQuadrantPoint (boundaryCrossingChart e.1.2) e.2 ∈ R}, ncard_empty, add_zero]

end FurtherNotions
