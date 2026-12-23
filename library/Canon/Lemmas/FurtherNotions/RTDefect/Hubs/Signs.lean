/-
Signs of edges with other names of their vertices and of triangles around a vertex.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Vertices

/-!
# Signs of renamed edges and of triangles around a vertex

If the orientations of edges are carried along with the names of their vertices, the directions of
the edges remain.  The triangles around a vertex of a decorated sphere have the same order.

## Main results

* `FurtherNotions.RTDefect.endSign_image`: edges with other names of their vertices.
* `FurtherNotions.RTDefect.IsStar.chain_isTri`: the triangles around a vertex.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

universe u

namespace FurtherNotions.RTDefect

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {f : ℕ → ℕ} {v x y z : ℕ} {δ : ℤˣ}

/-- An edge with other names of its vertices has the same direction. -/
theorem endSign_image (h : x ≠ y) (hf : f x ≠ f y)
    (ho : S'.orient {f x, f y} = S.orient {x, y} * relabelSign f {x, y}) :
    endSign S' (f x, f y) = endSign S (x, y) := by
  rw [endSign, endSign, ho, mul_assoc, relabelSign_pair h hf]

/-- Around a vertex of a decorated sphere there are triangles. -/
theorem IsStar.chain_isTri {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) (hv : v ∈ S.vertices) {l : List ℕ}
    (h : IsStar S v l) : Cycle.Chain (IsTri S 1 v) l := by
  obtain ⟨Q⟩ := nonempty_cyclicOrder hS hv
  have hm (i : ℕ) : Q.vertex i ∈ l :=
    (h.2.1 _).2 ⟨(ne_vertex Q i).symm, (mem_faces_link.1 (Q.vertex_mem i)).2.2⟩
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (hm 0)
  have hr : (s ++ Q.vertex 0 :: t).IsRotated (Q.vertex 0 :: (t ++ s)) := List.isRotated_append
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hn : (v :: Q.vertex 0 :: (t ++ s)).Nodup := (hr.perm.cons v).nodup_iff.1
    (List.nodup_cons.2 ⟨fun hv => ((h₂ v).1 hv).1 rfl, h₁⟩)
  rw [Cycle.coe_eq_coe.2 hr, chain_coe_iff] at h₃ ⊢
  refine ⟨isChain_isTri hn h₃.1, fun x hx y hy => ⟨?_, h₃.2 x hx y hy⟩⟩
  obtain rfl : Q.vertex 0 = y := by simpa using hy
  rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem ((List.mem_cons.1
    (hr.mem_iff.1 (hm 1))).resolve_left (Q.vertex_ne_succ 0).symm))] at hx
  have hx := List.mem_of_mem_getLast? hx
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  simpa using ⟨⟨fun e => hn.1.2 (e ▸ hx), hn.1.1⟩, fun e => hn.2.1 (e ▸ hx)⟩

end FurtherNotions.RTDefect
