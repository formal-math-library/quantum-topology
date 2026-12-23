/-
The polygonal transverse closed braids of the Markov theorem.
-/
import Canon.Knot.BallSurface.Proofs.PolygonLinks
import Canon.Lemmas.PLMarkov.Transverse.Defs
import Canon.Published3.Braid.PolygonalTransverseBraid

/-!
# Transverse closed braids made of straight edges

The transverse Markov theorem is proved for polygonal links given by lists of vertices, with one
inequality between the two ends of each edge.  The closed polygons with given families of vertices
ask the same inequalities at every point of the edge.

## Main results

* `Published3.Links.PolygonalBraid.braided_ofFn_iff`: the two notions agree on families of vertices.
* `Published3.Links.PolygonalBraid.braided_iff`: so they do on lists of vertices.
-/

open Set

namespace Published3.Links.PolygonalBraid

open PolyLink

variable {k : ℕ}

/-- The forms `r² dθ` and `dz + r² dθ` take the same value on the direction of a segment at each of
its points, and the ends of the segment determine it. -/
theorem forms_eq {p q x : R3} (hx : x ∈ segment ℝ p q) :
    x 0 * (q - p) 1 - x 1 * (q - p) 0 = cross2 p q ∧
      Knot.standardContactForm x (q - p) = Knot.contactIncrement p q := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  obtain rfl : b = 1 - a := by linarith
  constructor
  · simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · simp only [Knot.standardContactForm, Knot.contactIncrement, cross2, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, sub_apply, add_apply, smul_apply,
      PiLp.proj_apply]
    ring

/-- Closed polygons that wind counterclockwise about the axis have at least three vertices. -/
theorem two_le_of_cross2_pos {m : ℕ} {v : Fin (m + 1) → R3}
    (h : ∀ i, 0 < cross2 (v i) (v (i + 1))) : 2 ≤ m := by
  by_contra hm
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · have h0 := h 0
    rw [show (0 + 1 : Fin (0 + 1)) = 0 from rfl, cross2] at h0
    linarith [mul_comm (v 0 0) (v 0 1)]
  · have h0 := h 0
    have h1 := h 1
    rw [show (0 + 1 : Fin (1 + 1)) = 1 from rfl, cross2] at h0
    rw [show (1 + 1 : Fin (1 + 1)) = 0 from rfl, cross2] at h1
    linarith [mul_comm (v 0 0) (v 1 1), mul_comm (v 0 1) (v 1 0)]

/-- The families of vertices of closed polygons form a braided polygonal link exactly when the
polygons form a transverse closed braid. -/
theorem braided_ofFn_iff {m : Fin k → ℕ} (v : (j : Fin k) → Fin (m j + 1) → R3) :
    PolyLink.Braided (fun j => List.ofFn (v j)) ↔ IsPolygonalTransverseBraid v := by
  have hedge : ∀ p : R3 × R3 → Prop, (∀ e ∈ PolyLink.edges fun j => List.ofFn (v j), p e) ↔
      ∀ j i, p (v j i, v j (i + 1)) := fun p =>
    ⟨fun h j i => h _ ⟨j, Knot.ofFn_edge (v j) i⟩, fun h e ⟨j, he⟩ => by
      rw [Knot.edgeList_ofFn'] at he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
      exact h j i⟩
  constructor
  · rintro ⟨hemb, hpos, htr⟩
    refine ⟨Knot.injOn_polygonPoint (fun j => List.nodup_ofFn.1 (hemb.nodup j)) hemb,
      fun j i p hp => ?_⟩
    rw [(forms_eq hp).1, (forms_eq hp).2]
    exact ⟨(hedge _).1 hpos j i, (hedge _).1 htr j i⟩
  · rintro ⟨hinj, h⟩
    have h' := fun j i => h j i (v j i) (left_mem_segment ℝ _ _)
    have hpos : ∀ j i, 0 < cross2 (v j i) (v j (i + 1)) := fun j i =>
      (forms_eq (left_mem_segment ℝ (v j i) (v j (i + 1)))).1 ▸ (h' j i).1
    exact ⟨FarFloer.HaydenSundberg.embedded_of_injOn_polygonPoint
        (fun j => two_le_of_cross2_pos (hpos j)) hinj,
      (hedge fun e => 0 < cross2 e.1 e.2).2 hpos,
      (hedge fun e => 0 < Knot.contactIncrement e.1 e.2).2 fun j i =>
        (forms_eq (left_mem_segment ℝ (v j i) (v j (i + 1)))).2 ▸ (h' j i).2⟩

/-- A polygonal link is braided exactly when its lists of vertices are those of closed polygons that
form a transverse closed braid. -/
theorem braided_iff (P : PolyLink k) :
    P.Braided ↔ ∃ (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → R3),
      (∀ j, P j = List.ofFn (v j)) ∧ IsPolygonalTransverseBraid v := by
  constructor
  · intro h
    have hlen : ∀ j, (P j).length - 1 + 1 = (P j).length := fun j => by
      have := h.embedded.three_le j
      omega
    have hP : ∀ j, P j = List.ofFn fun i => (P j).get (Fin.cast (hlen j) i) := fun j =>
      List.ext_getElem (by simp [hlen j]) fun i _ _ => by rw [List.getElem_ofFn]; simp
    refine ⟨fun j => (P j).length - 1, fun j i => (P j).get (Fin.cast (hlen j) i), hP, ?_⟩
    rw [← braided_ofFn_iff, ← funext hP]
    exact h
  · rintro ⟨m, v, hP, h⟩
    rw [funext hP]
    exact (braided_ofFn_iff v).2 h

end Published3.Links.PolygonalBraid
