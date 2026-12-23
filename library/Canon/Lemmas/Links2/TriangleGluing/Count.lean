/-
Counting the edges of a closed surface glued from triangles.
-/
import Canon.Published2.TriangleGluing.Edge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Edges and sides of a gluing of triangles

* `edgeAt_eq_iff`: two sides lie on one edge exactly when they are equal or glued.
* `two_mul_card_edge`: twice the number of edges is three times the number of triangles.
* `sum_edge`: a sum over the edges of `f s + f (partner s)` is the sum of `f` over the sides.
* `ends_partner`: a side and its partner have the same ends.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

/-- Two sides lie on one edge exactly when they are equal or glued to each other. -/
theorem edgeAt_eq_iff (s s' : τ × Fin 3) :
    g.edgeAt s = g.edgeAt s' ↔ s' = s ∨ s' = g.partner s :=
  Quotient.eq (r := g.edgeSetoid)

/-- Every edge is the edge of a side. -/
theorem edgeAt_surjective : Function.Surjective g.edgeAt := Quotient.exists_rep

/-- The edges of a gluing of finitely many triangles are finitely many. -/
theorem finite_edge [Finite τ] : Finite g.Edge := .of_surjective g.edgeAt g.edgeAt_surjective

/-- The vertices of a gluing of finitely many triangles are finitely many. -/
theorem finite_vertex [Finite τ] : Finite g.Vertex := .of_surjective g.vertexAt Quot.exists_rep

/-- The sides on the edge of `s` are `s` and its partner. -/
theorem filter_edgeAt [DecidableEq τ] [Fintype τ] [DecidableEq g.Edge] (s : τ × Fin 3) :
    ({s' | g.edgeAt s' = g.edgeAt s} : Finset (τ × Fin 3)) = {s, g.partner s} := by
  ext s'
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, eq_comm (a := g.edgeAt s'),
    edgeAt_eq_iff, and_iff_right (Finset.mem_univ _)]

/-- A sum over the edges, whose term at the edge of a side `s` is `f s + f (partner s)`, is the sum
of `f` over all sides. -/
theorem sum_edge [Fintype τ] [Fintype g.Edge] {M : Type*} [AddCommMonoid M] (f : τ × Fin 3 → M)
    (F : g.Edge → M) (hF : ∀ s, F (g.edgeAt s) = f s + f (g.partner s)) :
    ∑ e, F e = ∑ s, f s := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := g.edgeAt) (f := f)]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨s, rfl⟩ := g.edgeAt_surjective e
  rw [hF s]
  exact ((Finset.sum_congr (g.filter_edgeAt s) fun _ _ => rfl).trans
    (Finset.sum_pair (g.partner_ne s).symm)).symm

/-- **Twice the number of edges is three times the number of triangles**: each edge has two sides.
-/
theorem two_mul_card_edge [Finite τ] : 2 * Nat.card g.Edge = 3 * Nat.card τ := by
  have := Fintype.ofFinite τ
  have := g.finite_edge
  have := Fintype.ofFinite g.Edge
  have h := g.sum_edge (fun _ => 1) (fun _ => 2) fun _ => rfl
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_one] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- The ends of the partner of a side are the ends of the side, in one of the two orders. -/
theorem ends_partner (s : τ × Fin 3) :
    g.vertexAt ((g.partner s).1, (g.partner s).2 + 1) = g.vertexAt (s.1, s.2 + 1) ∧
        g.vertexAt ((g.partner s).1, (g.partner s).2 + 2) = g.vertexAt (s.1, s.2 + 2) ∨
      g.vertexAt ((g.partner s).1, (g.partner s).2 + 1) = g.vertexAt (s.1, s.2 + 2) ∧
        g.vertexAt ((g.partner s).1, (g.partner s).2 + 2) = g.vertexAt (s.1, s.2 + 1) := by
  have key : ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 3), π (i + 1) = π i + 1 ∧ π (i + 2) = π i + 2 ∨
      π (i + 2) = π i + 1 ∧ π (i + 1) = π i + 2 := by decide
  have h1 : ∀ a, s.2 ≠ a → g.vertexAt ((g.partner s).1, g.vertexMap s a) = g.vertexAt (s.1, a) :=
    fun a ha => (Quot.sound ⟨s.2, ha, rfl⟩).symm
  rw [← g.vertexMap_self]
  rcases key (g.vertexMap s) s.2 with h | h
  · exact .inl ⟨h.1 ▸ h1 _ (by simp), h.2 ▸ h1 _ (by simp)⟩
  · exact .inr ⟨h.1 ▸ h1 _ (by simp), h.2 ▸ h1 _ (by simp)⟩

end Published2.TriangleGluing
