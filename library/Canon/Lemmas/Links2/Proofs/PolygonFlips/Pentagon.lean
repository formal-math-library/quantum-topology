import Canon.Lemmas.Links2.Proofs.PolygonFlips.Flip
import Canon.Published2.PolygonFlip.Homotopy

/-!
# Pentagons of flips

The proofs on the one-loop invariant read a pentagon of the associahedron off the sets of triangles
of its five corners, in an order that names the two ways from one corner to another. The official
notion lists the corners in their cyclic order.

## Main statements

* `Published2.Links.PolygonFlips.isPentagon_triangles_iff`: both give the same pentagons.
-/

open Finset

namespace Published2.Links.PolygonFlips

open Published2.PolygonFlip
open SpineCalculus.PolygonFlips (fan)

variable {n : ℕ} {T A B C D E : PolygonTriangulation n} {a b c d e : Fin (n + 3)}
  {R : Finset (Finset (Fin (n + 3)))}

/-- If the diagonals of a pentagon meet at `a`, no triangle has the vertices `b` and `d`. -/
theorem notMem_of_fan (hT : triangles T = fan a b c d e ∪ R) (hbd : b ≠ d)
    (t : Finset (Fin (n + 3))) (hb : b ∈ t) (hd : d ∈ t) : t ∉ R := fun ht =>
  not_isEdge (T := T) (a := a) (c := c) (by simp [hT, fan]) (by simp [hT, fan]) hbd
    (isEdge_of_mem_triangles (t := t) (by simp [hT, ht]) hb hd hbd)

/-- **Pentagons of flips.** The sets of triangles of five triangulations of a polygon form a
pentagon in the sense of the proofs, with `A`, `B`, `C` and `A`, `D`, `E`, `C` as the two ways
around it, if and only if `A`, `D`, `E`, `C`, `B` are the corners of an official pentagon in their
order. -/
theorem isPentagon_triangles_iff : SpineCalculus.PolygonFlips.IsPentagon (triangles A) (triangles B)
    (triangles C) (triangles D) (triangles E) ↔ IsPentagon ![A, D, E, C, B] := by
  constructor
  · rintro ⟨a, b, c, d, e, X, -, -, hA, hB, hC, hD, hE⟩
    refine ⟨![a, b, c, d, e], X, fun i => ?_⟩
    fin_cases i
    exacts [hA.trans (union_comm _ _), hD.trans (union_comm _ _), hE.trans (union_comm _ _),
      hC.trans (union_comm _ _), hB.trans (union_comm _ _)]
  · rintro ⟨v, R, h⟩
    have hA : triangles A = fan (v 0) (v 1) (v 2) (v 3) (v 4) ∪ R := (h 0).trans (union_comm _ _)
    have hD : triangles D = fan (v 2) (v 3) (v 4) (v 0) (v 1) ∪ R := (h 1).trans (union_comm _ _)
    have hE : triangles E = fan (v 4) (v 0) (v 1) (v 2) (v 3) ∪ R := (h 2).trans (union_comm _ _)
    have hC : triangles C = fan (v 1) (v 2) (v 3) (v 4) (v 0) ∪ R := (h 3).trans (union_comm _ _)
    have hB : triangles B = fan (v 3) (v 4) (v 0) (v 1) (v 2) ∪ R := (h 4).trans (union_comm _ _)
    obtain ⟨h1, h2, h3⟩ := ne_of_mem_triangles (T := A) (a := v 0) (b := v 1) (c := v 2)
      (by simp [hA, fan])
    obtain ⟨h4, h5, h6⟩ := ne_of_mem_triangles (T := A) (a := v 0) (b := v 3) (c := v 4)
      (by simp [hA, fan])
    obtain ⟨h7, h8, -⟩ := ne_of_mem_triangles (T := D) (a := v 2) (b := v 3) (c := v 4)
      (by simp [hD, fan])
    obtain ⟨h9, h10, -⟩ := ne_of_mem_triangles (T := C) (a := v 1) (b := v 3) (c := v 4)
      (by simp [hC, fan])
    refine ⟨v 0, v 1, v 2, v 3, v 4, R, by simp [*], ?_, hA, hB, hC, hD, hE⟩
    have k1 := notMem_of_fan hA h9
    have k2 := notMem_of_fan hC h8
    have k3 := notMem_of_fan hB h10.symm
    have k4 := notMem_of_fan hE h2
    have k5 := notMem_of_fan hD h4.symm
    simp only [fan, disjoint_union_right, disjoint_insert_right, disjoint_singleton_right]
    refine ⟨⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      first
        | (refine k1 _ ?_ ?_ <;> simp; done)
        | (refine k2 _ ?_ ?_ <;> simp; done)
        | (refine k3 _ ?_ ?_ <;> simp; done)
        | (refine k4 _ ?_ ?_ <;> simp; done)
        | (refine k5 _ ?_ ?_ <;> simp)

end Published2.Links.PolygonFlips
