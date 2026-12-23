import Canon.Lemmas.Lee.CycleCertificate
import Canon.Topology.Knot.Khovanov.CubeComplex

/-!
# Signs of the edges of the cube

The certificates of Lee cycles describe a vertex of the cube `{0, 1}ⁿ` by a natural number, whose
binary digits are the coordinates of the vertex.  `KhovanovB.CircleTable.edgeSignNum m c` is then
the official sign `Khovanov.CubeEdge.sign` of the edge that changes the coordinate `c` of the
vertex `m`.

## Main results

* `Published2.Links.EdgeSign.edgeSignNum_eq_sign_ofTail`: the sign of a vertex and a direction.
* `Published2.Links.EdgeSign.sign_eq_edgeSignNum`: the sign of any edge of the cube.
-/

open Khovanov KhovanovB.CircleTable

namespace Published2.Links.EdgeSign

variable {n : ℕ}

/-- The official sign of an edge of the cube is the sign computed from any number whose binary
digits are the coordinates of the tail of the edge. -/
theorem sign_eq_edgeSignNum_of_testBit (ξ : CubeEdge (Fin n)) {m : ℕ}
    (hm : ∀ k < ξ.star, m.testBit k = ξ.tail k) : (ξ.sign : ℤ) = edgeSignNum m ξ.star := by
  have h : (Finset.univ.filter fun k => k < ξ.star ∧ ξ.label k = some true).card =
      ((Finset.range ξ.star).filter fun k => m.testBit k = true).card := by
    refine Finset.card_bij (fun k _ => (k : ℕ)) (fun k hk => ?_) (fun _ _ _ _ => Fin.ext)
      fun k hk => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hm k hk.1, CubeEdge.tail, hk.1, hk.2]
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hlt : (⟨k, hk.1.trans ξ.star.isLt⟩ : Fin n) < ξ.star := hk.1
      have hne := mt (ξ.label_eq_none_iff _).1 hlt.ne
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
      have := hm _ hlt
      simp only [CubeEdge.tail, hb, Option.getD_some, hk.2] at this
      exact ⟨⟨k, _⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, this ▸ hb⟩, rfl⟩
  simp [CubeEdge.sign, edgeSignNum, h]

/-- The sign of the direction `c` at the vertex with the binary digits of `m` is the official sign
of the edge through this vertex in this direction, in every cube that has the coordinate `c`. -/
theorem edgeSignNum_eq_sign_ofTail (m : ℕ) (c : Fin n) :
    edgeSignNum m c = (CubeEdge.ofTail (fun k : Fin n => m.testBit k) c).sign := by
  refine (sign_eq_edgeSignNum_of_testBit (CubeEdge.ofTail _ c) fun k hk => ?_).symm
  simp [CubeEdge.tail, CubeEdge.ofTail, Function.update_of_ne (ne_of_lt hk : k ≠ c)]

/-- The official sign of an edge of the cube is the sign computed from the number whose binary
digits are the coordinates of its tail. -/
theorem sign_eq_edgeSignNum (ξ : CubeEdge (Fin n)) :
    (ξ.sign : ℤ) = edgeSignNum (Nat.ofBits ξ.tail) ξ.star :=
  sign_eq_edgeSignNum_of_testBit ξ fun k _ => Nat.testBit_ofBits_lt _ _ k.isLt

end Published2.Links.EdgeSign
