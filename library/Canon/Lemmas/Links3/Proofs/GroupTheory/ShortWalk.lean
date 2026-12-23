import Canon.Lemmas.LowDimensionalTopology.Lerf.Cut
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Short walks in a group

`LowDimensionalTopology.Near S r a b` says that at most `r` steps `g ↦ s * g` with `s` in `S` lead from `a` to
`b`.  For a symmetric `S` this is a bound on a distance in the Cayley graph of `S`.  The edges of
that graph multiply on the right, so the distance is taken between the inverses.
-/

namespace Published3.Links.ShortWalk

open LowDimensionalTopology SimpleGraph

variable {K : Type*} [Group K] {S : Finset K}

/-- A walk in the Cayley graph, read at the inverses, is a sequence of steps. -/
private theorem exists_endPoint_eq (hS : ∀ s ∈ S, s⁻¹ ∈ S) {a b : K}
    (p : (mulCayley (S : Set K)).Walk a b) :
    ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ l.length = p.length ∧ endPoint l a⁻¹ = b⁻¹ := by
  induction p with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | @cons a c b h p ih =>
    obtain ⟨l, hl, hn, e⟩ := ih
    obtain ⟨s, hs, e'⟩ : ∃ s ∈ S, s * a⁻¹ = c⁻¹ := by
      obtain ⟨-, g, hg, rfl | rfl⟩ := (mulCayley_adj' _ _ _).1 h
      · exact ⟨g⁻¹, hS g hg, (mul_inv_rev a g).symm⟩
      · exact ⟨g, hg, by simp⟩
    exact ⟨s :: l, by simpa [hs] using hl, by simp [hn], by rw [endPoint, e', e]⟩

/-- **Short walks** for a symmetric set of steps are short distances in its Cayley graph. -/
theorem near_iff_edist_le (hS : ∀ s ∈ S, s⁻¹ ∈ S) (r : ℕ) (a b : K) :
    Near S r a b ↔ (mulCayley (S : Set K)).edist a⁻¹ b⁻¹ ≤ r := by
  constructor
  · rintro ⟨l, hl, hr, rfl⟩
    refine le_trans ?_ (Nat.cast_le.2 hr)
    clear hr
    induction l generalizing a with
    | nil => simp [endPoint]
    | cons s l ih =>
      have hs : (mulCayley (S : Set K)).edist a⁻¹ (s * a)⁻¹ ≤ 1 := by
        by_cases h : a⁻¹ = (s * a)⁻¹
        · simp [← h]
        · exact (edist_eq_one_iff_adj.2 ((mulCayley_adj' _ _ _).2
            ⟨h, s, hl s (by simp), Or.inr (by simp)⟩)).le
      have ih' := ih (s * a) fun t ht => hl t (by simp [ht])
      refine SimpleGraph.edist_triangle.trans ((add_le_add hs ih').trans ?_)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
  · intro h
    have hr : (mulCayley (S : Set K)).Reachable a⁻¹ b⁻¹ :=
      edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top r) h)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    obtain ⟨l, hl, hn, e⟩ := exists_endPoint_eq hS p
    rw [inv_inv, inv_inv] at e
    exact ⟨l, hl, by rw [hn]; exact_mod_cast hp ▸ h, e⟩

end Published3.Links.ShortWalk
