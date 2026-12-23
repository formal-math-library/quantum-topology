/-
The cycles of wedges at the edges of an oriented ideal triangulation.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The cycle at an edge

The wedges at an edge form two cycles under passing to the next wedge, exchanged by reversal.  The
cycle of the chosen wedge `repWedge e` orders the tetrahedra around the edge: every wedge at `e`
has a place in it, either itself or reversed.

* `TuraevViro.GluedTetrahedra.edgeLength`: the number of wedges in the cycle of an edge.
* `TuraevViro.GluedTetrahedra.forwardWedge`, `TuraevViro.GluedTetrahedra.place`: the wedge in the
  cycle and its place.
-/

noncomputable section

open Function Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)

/-- A wedge and its reverse have one edge. -/
theorem Wedge.edgeClass_reverse (s : T.Wedge) :
    Wedge.edgeClass T (Wedge.reverse T s) = Wedge.edgeClass T s := by
  simp only [Wedge.edgeClass, Wedge.reverse, Perm.mul_apply,
    show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (0 : Fin 4) 1 0 = 1 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (0 : Fin 4) 1 1 = 0 by decide]
  exact Decoration.joinEdge_symm _ _ _

include h in
/-- A wedge and the next one have one edge. -/
theorem Wedge.edgeClass_nextWedge (s : T.Wedge) :
    Wedge.edgeClass T (nextWedge h s) = Wedge.edgeClass T s := by
  rw [Wedge.edgeClass_eq, Wedge.edgeClass_eq, vertexAt_nextWedge]

/-- The number of wedges in the cycle of an edge. -/
def edgeLength (e : T.Edge) : ℕ :=
  minimalPeriod (nextWedge h) (repWedge e)

/-- The cycle of an edge closes up. -/
theorem iterate_edgeLength (e : T.Edge) :
    (nextWedge h)^[edgeLength h e] (repWedge e) = repWedge e :=
  iterate_minimalPeriod

/-- The cycle of an edge is not empty. -/
theorem edgeLength_pos (e : T.Edge) : 0 < edgeLength h e := by
  refine minimalPeriod_pos_of_mem_periodicPts
    ((nextWedgePerm h).injective.mem_periodicPts (repWedge e))

/-- The places in the cycle of an edge are distinct. -/
theorem eq_of_iterate_eq {e : T.Edge} {i j : ℕ} (hi : i < edgeLength h e)
    (hj : j < edgeLength h e)
    (he : (nextWedge h)^[i] (repWedge e) = (nextWedge h)^[j] (repWedge e)) : i = j :=
  iterate_injOn_Iio_minimalPeriod hi hj he

include h in
/-- The wedges in the cycle of an edge are at the edge. -/
theorem edgeClass_iterate (e : T.Edge) (i : ℕ) :
    Wedge.edgeClass T ((nextWedge h)^[i] (repWedge e)) = e := by
  induction i with
  | zero => exact edgeClass_repWedge e
  | succ i ih => rw [iterate_succ_apply', Wedge.edgeClass_nextWedge h, ih]

/-- Every wedge or its reverse is in the cycle of its edge. -/
theorem exists_iterate_eq (s : T.Wedge) :
    ∃ i < edgeLength h (Wedge.edgeClass T s),
      (nextWedge h)^[i] (repWedge (Wedge.edgeClass T s)) = s ∨
        (nextWedge h)^[i] (repWedge (Wedge.edgeClass T s)) = Wedge.reverse T s := by
  set r := repWedge (Wedge.edgeClass T s) with hr
  have hedge : CuspVertex.edge T (T.vertexAt (Wedge.corner T r)) =
      CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := by
    rw [← Wedge.edgeClass_eq, ← Wedge.edgeClass_eq, hr, edgeClass_repWedge]
  have key : ∀ u, (nextWedgePerm h).SameCycle r u →
      ∃ i < edgeLength h (Wedge.edgeClass T s), (nextWedge h)^[i] r = u := by
    intro u hu
    obtain ⟨i, -, -, hi⟩ := hu.exists_pow_eq''
    refine ⟨i % edgeLength h (Wedge.edgeClass T s), Nat.mod_lt _ (edgeLength_pos h _), ?_⟩
    rw [edgeLength, iterate_mod_minimalPeriod_eq, ← hi, Perm.coe_pow]
    rfl
  rcases CuspVertex.eq_or_opposite hedge with hv | hv
  · obtain ⟨i, hi, e⟩ := key s (sameCycle_of_vertexAt_eq h hv.symm)
    exact ⟨i, hi, Or.inl e⟩
  · have hrev : T.vertexAt (Wedge.corner T r) =
        T.vertexAt (Wedge.corner T (Wedge.reverse T s)) := by
      have hop : T.vertexAt (Wedge.corner T (Wedge.reverse T s)) =
          CuspVertex.opposite T (T.vertexAt (Wedge.corner T s)) := by
        refine congrArg T.vertexAt (Subtype.ext ?_)
        simp [Wedge.corner, Wedge.reverse, Perm.mul_apply,
          show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide,
          show swap (0 : Fin 4) 1 0 = 1 by decide, show swap (0 : Fin 4) 1 1 = 0 by decide]
      rw [hop, hv]
      generalize T.vertexAt (Wedge.corner T s) = v
      obtain ⟨⟨⟨t, a, c⟩, hac⟩, rfl⟩ := Quot.mk_surjective v
      rfl
    obtain ⟨i, hi, e⟩ := key _ (sameCycle_of_vertexAt_eq h hrev)
    exact ⟨i, hi, Or.inr e⟩

/-- The place of a wedge in the cycle of its edge, reversed if necessary. -/
def place (s : T.Wedge) : ℕ :=
  (exists_iterate_eq h s).choose

/-- The wedge or its reverse, whichever is in the cycle of the edge. -/
def forwardWedge (s : T.Wedge) : T.Wedge :=
  (nextWedge h)^[place h s] (repWedge (Wedge.edgeClass T s))

theorem place_lt (s : T.Wedge) : place h s < edgeLength h (Wedge.edgeClass T s) :=
  (exists_iterate_eq h s).choose_spec.1

theorem forwardWedge_eq_or (s : T.Wedge) :
    forwardWedge h s = s ∨ forwardWedge h s = Wedge.reverse T s :=
  (exists_iterate_eq h s).choose_spec.2

/-- Two wedges in the forward orbit of one wedge are in one cycle. -/
theorem sameCycle_of_iterate_eq {r u v : T.Wedge} {i j : ℕ}
    (hu : (nextWedge h)^[i] r = u) (hv : (nextWedge h)^[j] r = v) :
    (nextWedgePerm h).SameCycle u v := by
  have key : ∀ k : ℕ, (nextWedgePerm h).SameCycle r ((nextWedge h)^[k] r) := fun k =>
    ⟨k, by rw [zpow_natCast, Perm.coe_pow]; rfl⟩
  exact (hu ▸ key i).symm.trans (hv ▸ key j)

/-- The place is determined by being in the cycle. -/
theorem place_eq {s : T.Wedge} {e : T.Edge} {i : ℕ} (hi : i < edgeLength h e)
    (hs : (nextWedge h)^[i] (repWedge e) = s ∨
      (nextWedge h)^[i] (repWedge e) = Wedge.reverse T s) :
    Wedge.edgeClass T s = e ∧ place h s = i ∧
      forwardWedge h s = (nextWedge h)^[i] (repWedge e) := by
  obtain rfl : Wedge.edgeClass T s = e := by
    rcases hs with hs | hs
    · rw [← hs, edgeClass_iterate h]
    · rw [← Wedge.edgeClass_reverse, ← hs, edgeClass_iterate h]
  have hij : place h s = i := by
    rcases hs with hs | hs <;> rcases (exists_iterate_eq h s).choose_spec.2 with he | he
    · exact eq_of_iterate_eq h (place_lt h s) hi (he.trans hs.symm)
    · exact absurd (sameCycle_of_iterate_eq h hs he) (not_sameCycle_reverse h s)
    · exact absurd (sameCycle_of_iterate_eq h he hs) (not_sameCycle_reverse h s)
    · exact eq_of_iterate_eq h (place_lt h s) hi (he.trans hs.symm)
  exact ⟨rfl, hij, by rw [forwardWedge, hij]⟩

/-- The forward wedge of the reverse. -/
theorem forwardWedge_reverse (s : T.Wedge) :
    place h (Wedge.reverse T s) = place h s ∧
      forwardWedge h (Wedge.reverse T s) = forwardWedge h s := by
  have := place_eq h (s := Wedge.reverse T s) (place_lt h s) (by
    rw [Wedge.reverse_reverse]
    exact (forwardWedge_eq_or h s).symm)
  exact this.2

end TuraevViro.GluedTetrahedra

end
