import Canon.Lemmas.Links2.EdgeDegree
import Canon.Lemmas.SpineCalculus.EdgeWedges
import Canon.Published2.FacePairing

/-!
# The number of wedges around an edge

The proofs wind around an edge of an oriented ideal triangulation through wedges, which are even
orderings of the vertices of a tetrahedron.  The walk is the one from place to place around the
edge, so it returns after as many steps as the degree of the edge says.

## Main results

* `Published2.Links.EdgeDegree.wedgePeriod_eq_degree`: the number of wedges in a cycle.
-/

open Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus Published2.EdgeDegree
open Published2.FacePairing (facePairing)

namespace Published2.Links.EdgeDegree

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The place of a wedge in the cycle around its edge: the two faces are the ones opposite to its
last two vertices. -/
private def placeOfWedge (w : T.Wedge) : Corner T.Tet :=
  ⟨(w.1, w.2.1 3, w.2.1 2), w.2.1.injective.ne (by decide)⟩

private theorem placeOfWedge_injective : Injective (placeOfWedge (T := T)) := by
  rintro ⟨t, π, hπ⟩ ⟨t', π', hπ'⟩ h
  simp only [placeOfWedge, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h3, h2⟩ := h
  have key : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 → σ 3 = 3 → σ 2 = 2 → σ = 1 := by
    decide
  have h1 := key (π⁻¹ * π') (by simp [hπ, hπ']) (by simp [← h3]) (by simp [← h2])
  obtain rfl := inv_mul_eq_one.1 h1
  rfl

private theorem placeOfWedge_nextWedge (h : T.IsOrientedIdeal) (w : T.Wedge) :
    placeOfWedge (nextWedgePerm h w) = next (facePairing T) (placeOfWedge w) := by
  refine Subtype.ext ?_
  simp [placeOfWedge, nextWedgePerm, nextWedge, next, facePairing]

/-- **The cycle of wedges around an edge is as long as the degree of the edge.** -/
theorem wedgePeriod_eq_degree (h : T.IsOrientedIdeal) (w : T.Wedge) :
    wedgePeriod h w =
      degree (facePairing T) (simplex (facePairing T) w.1 {w.2.1 0, w.2.1 1}) := by
  have h1 : (placeOfWedge w).edge = (w.1, {w.2.1 0, w.2.1 1}) := by
    refine Prod.ext rfl (Finset.ext fun c => ?_)
    obtain ⟨i, rfl⟩ := w.2.1.surjective c
    simp only [Corner.edge, placeOfWedge, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, w.2.1.injective.eq_iff]
    revert i
    decide
  have h2 := degree_eq_minimalPeriod (g := facePairing T) (placeOfWedge w)
  rw [h1] at h2
  rw [h2, wedgePeriod, minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have h3 : placeOfWedge ((nextWedgePerm h)^[n] w) = (next (facePairing T))^[n] (placeOfWedge w) :=
    Semiconj.iterate_right (placeOfWedge_nextWedge h) n w
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, ← h3, placeOfWedge_injective.eq_iff]

end Published2.Links.EdgeDegree
