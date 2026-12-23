/-
The ends of a tangle of a surface.
-/
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Topology.FinitePieces
import Canon.Published2.SurfaceTangle

/-!
# The ends of a tangle

An end of a tangle is a connected component of the part of the tangle over the boundary of the
surface.  The ends are vertical segments, two for each arc of the tangle.

## Main results

* `Published2.SurfaceTangle.fst_eq_of_mk_eq`: the points of one end lie over one point of the
  surface.
* `Published2.SurfaceTangle.exists_equiv_ends`: there are twice as many ends as arcs.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*} {T : SurfaceTangle I S L}

/-- The points of one end of a tangle lie over one point of the surface. -/
theorem fst_eq_of_mk_eq [T2Space S] {p q : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)}
    (h : ConnectedComponents.mk p = ConnectedComponents.mk q) : p.1.1 = q.1.1 := by
  obtain ⟨n, m, c, a, σ, hpar, hB, -⟩ := T.2
  obtain ⟨e, he⟩ := hpar.exists_mem_endSegment (hB ▸ q.2.1)
    (Skein.TangleStack.mem_boundary_prod_real_iff.2 q.2.2)
  have hsub := hpar.subset_endSegment_of_isPreconnected
    ((isPreconnected_connectedComponent (x := q)).image _ continuous_subtype_val.continuousOn)
    (by
      rintro _ ⟨y, -, rfl⟩
      exact ⟨hB ▸ y.2.1, Skein.TangleStack.mem_boundary_prod_real_iff.2 y.2.2⟩)
    (mem_image_of_mem _ mem_connectedComponent) he
  rw [hpar.fst_eq_of_mem_endSegment he,
    hpar.fst_eq_of_mem_endSegment (hsub (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 h)))]

/-- The ends of a tangle are the two ends of each of its arcs, so there are twice as many ends as
arcs. -/
theorem exists_equiv_ends [T2Space S] (T : SurfaceTangle I S L) :
    ∃ m, Nonempty (ConnectedComponents ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S) ≃ Fin m × Bool) := by
  obtain ⟨n, m, c, a, σ, hpar, hB, -⟩ := T.2
  have h : T.1.1 ∩ Prod.fst ⁻¹' I.boundary S = ⋃ e : Fin m × Bool, Skein.endSegment a e := by
    rw [hB]
    ext p
    rw [mem_iUnion]
    constructor
    · exact fun hp => hpar.exists_mem_endSegment hp.1
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 hp.2)
    · rintro ⟨e, he⟩
      exact ⟨(hpar.endSegment_subset e he).1,
        Skein.TangleStack.mem_boundary_prod_real_iff.1 (hpar.endSegment_subset e he).2⟩
  rw [h]
  exact ⟨m, FinitePieces.nonempty_connectedComponents_equiv
    (fun e => ⟨⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩, hpar.isPreconnected_endSegment e⟩)
    (fun e => (hpar.isCompact_endSegment e).isClosed) fun e e' hne =>
      Set.disjoint_left.2 fun p hp hp' => hne (hpar.eq_of_mem_endSegment hp hp')⟩

end Published2.SurfaceTangle
