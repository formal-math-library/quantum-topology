/-
The triangles around a vertex of a labelled surface.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles
import Canon.Lemmas.FurtherNotions.RTDefect.Triangles

/-!
# The triangles around a vertex

The neighbours of a vertex of a labelled surface have a cyclic order.  The vertex spans a triangle
in the positive order with a neighbour and the next one, and with no others.

## Main results

* `FurtherNotions.RTDefect.isTri_vertex`, `FurtherNotions.RTDefect.IsTri.eq_vertex`: these triangles.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

universe u

namespace FurtherNotions.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- The triangles at a vertex in the positive order. -/
theorem isTri_vertex {v : ℕ} (C : CyclicOrder (S.link v)) (i : ℕ) :
    IsTri S 1 v (C.vertex i) (C.vertex (i + 1)) :=
  ⟨by simp [ne_vertex C, C.vertex_ne_succ], C.triangle i⟩

/-- The vertex after a vertex around a third one. -/
theorem IsTri.eq_vertex {v i w : ℕ} {C : CyclicOrder (S.link v)}
    (h : IsTri S 1 v (C.vertex i) w) : w = C.vertex (i + 1) := by
  obtain ⟨hn, hf, hs⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨j, hj⟩ := exists_triangle C (mem_facesOf.2 ⟨hf, card_eq_three.2
    ⟨_, _, _, hn.1.1, hn.1.2, hn.2.1, rfl⟩⟩) (mem_insert_self _ _)
  have hm {x : ℕ} (hx : x ∈ ({v, C.vertex i, w} : Finset ℕ)) (hxv : v ≠ x) :
      x = C.vertex j ∨ x = C.vertex (j + 1) := by
    rw [hj] at hx
    simpa [hxv.symm] using hx
  have hw := hm (by simp) hn.1.2
  rcases hm (by simp) hn.1.1 with hi | hi
  · rw [C.vertex_eq_iff.2 (Nat.ModEq.add_right 1 (C.vertex_eq_iff.1 hi))]
    exact hw.resolve_left fun e => hn.2.1 (hi.trans e.symm)
  · rw [hi, hw.resolve_right fun e => hn.2.1 (hi.trans e.symm)] at hs
    exact absurd ((isTri_vertex C j).swap.2.2.symm.trans hs) (by decide)

end FurtherNotions.RTDefect
