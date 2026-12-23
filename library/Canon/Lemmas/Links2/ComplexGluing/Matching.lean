/-
Matching the vertices of two tetrahedra with a common face.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic

/-!
# Matching the vertices of two tetrahedra with a common face

Two tetrahedra with numbered vertices have a face in common.  The numbers of the three common
vertices in the two tetrahedra match, and so do the numbers of the two other vertices.

## Main results

* `Published2.ComplexGluing.apply_invFun`: the number in one tetrahedron of a common vertex.
* `Published2.ComplexGluing.bijective_matching`: the matching is a bijection.
* `Published2.ComplexGluing.matching_matching`: matched in the other direction the vertices return.
-/

namespace Published2.ComplexGluing

variable {V : Type*} {p q : Fin 4 ↪ V} {a b : Fin 4}

/-- A vertex of the face of `p` opposite to `a` is a vertex of `q`. -/
theorem apply_invFun (h : ({b}ᶜ : Finset (Fin 4)).map q = ({a}ᶜ : Finset (Fin 4)).map p) {c : Fin 4}
    (hc : c ≠ a) : Function.invFun q (p c) ≠ b ∧ q (Function.invFun q (p c)) = p c := by
  have h1 : p c ∈ ({b}ᶜ : Finset (Fin 4)).map q := by
    rw [h]
    exact Finset.mem_map_of_mem p (by simpa using hc)
  obtain ⟨d, hd, hdc⟩ := Finset.mem_map.1 h1
  rw [← hdc, Function.leftInverse_invFun q.injective d]
  exact ⟨by simpa using hd, rfl⟩

/-- The common vertices match, and the other vertex of `p` goes to that of `q`. -/
theorem bijective_matching
    (h : ({b}ᶜ : Finset (Fin 4)).map q = ({a}ᶜ : Finset (Fin 4)).map p) :
    Function.Bijective fun c => if c = a then b else Function.invFun q (p c) := by
  rw [← Finite.injective_iff_bijective]
  intro c d hcd
  dsimp only at hcd
  split_ifs at hcd with hc hd hd
  · rw [hc, hd]
  · exact absurd hcd.symm (apply_invFun h hd).1
  · exact absurd hcd (apply_invFun h hc).1
  · exact p.injective (by rw [← (apply_invFun h hc).2, hcd, (apply_invFun h hd).2])

/-- Matched from `p` to `q` and back, every vertex returns. -/
theorem matching_matching
    (h : ({b}ᶜ : Finset (Fin 4)).map q = ({a}ᶜ : Finset (Fin 4)).map p) (c : Fin 4) :
    (if (if c = a then b else Function.invFun q (p c)) = b then a
      else Function.invFun p (q (if c = a then b else Function.invFun q (p c)))) = c := by
  by_cases hc : c = a
  · rw [if_pos hc, if_pos rfl, hc]
  · rw [if_neg hc, if_neg (apply_invFun h hc).1, (apply_invFun h hc).2,
      Function.leftInverse_invFun p.injective c]

end Published2.ComplexGluing
