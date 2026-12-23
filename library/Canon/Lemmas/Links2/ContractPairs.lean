import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Classes of uni-trivalent graphs that differ

For the tests of `Canon.Published2.LegPairing`.

* `Jacobi.Space.one_ne_zero_empty`: the class of the empty graph does not vanish.
* `Jacobi.Space.vertexProj_of_mem_trivalentPart`: the projections on the parts spanned by the graphs
  with a given number of trivalent vertices.
-/

namespace Jacobi.Space

variable (R : Type*) [CommRing R]

/-- The class of the empty graph does not vanish over a nontrivial ring. -/
theorem one_ne_zero_empty [Nontrivial R] : (1 : Space R Empty) ≠ 0 := fun h => by
  have h1 := epsilonWeight_cls R (fun e : Empty => e.elim) (Diagram.nil (Fin 0) Empty)
  have h2 : (Diagram.nil (Fin 0) Empty).cls R = 1 := rfl
  rw [h2, h, map_zero] at h1
  have h3 : (Diagram.nil (Fin 0) Empty).stateSum epsilonInt (fun e : Empty => e.elim) = 1 := by
    decide
  rw [h3, Int.cast_one] at h1
  exact zero_ne_one h1

variable {R} in
/-- An element of the part spanned by the graphs with `i` trivalent vertices is its own projection
on this part, and its other projections vanish. -/
theorem vertexProj_of_mem_trivalentPart {L : Type*} [DecidableEq L] {i d : ℕ} {x : Space R L}
    (hx : x ∈ trivalentPart R L i) : vertexProj R L d x = if i = d then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    exact vertexProj_of R d i D
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul r x _ hx => rw [map_smul, hx]; split_ifs <;> simp

end Jacobi.Space
