import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.Published2.SuThree.PrincipalGraph

/-!
# Depths in the principal graphs of `su(3)`

In the principal graph of `su(3)` at level `k` an even vertex `(a, b)` has depth
`2 max (a + 2 b) (2 a + b) / 3`, and there is a similar formula for odd vertices
(`Published2.SuThree.isLevel_principalGraph`).
-/

namespace Published2.SuThree

open Published2.PointedGraph

variable {k : ℕ}

/-- The edges of the principal graph. -/
theorem principalGraph_adj_ne_zero_iff {l m : Vertex k} : (principalGraph k).adj l m ≠ 0 ↔
    (m.1.1.val = l.1.1.val + 1 ∧ m.1.2.val = l.1.2.val) ∨
      (m.1.1.val + 1 = l.1.1.val ∧ m.1.2.val = l.1.2.val + 1) ∨
      (m.1.1.val = l.1.1.val ∧ m.1.2.val + 1 = l.1.2.val) ∨
      (l.1.1.val = m.1.1.val + 1 ∧ l.1.2.val = m.1.2.val) ∨
      (l.1.1.val + 1 = m.1.1.val ∧ l.1.2.val = m.1.2.val + 1) ∨
      (l.1.1.val = m.1.1.val ∧ l.1.2.val + 1 = m.1.2.val) := by
  have e : (principalGraph k).adj l m = if _ then 1 else 0 := SimpleGraph.adjMatrix_apply _ _ _
  rw [e, ne_eq, ite_eq_right_iff, Classical.not_imp, SimpleGraph.fromRel_adj, ne_eq, Subtype.ext_iff,
    Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

/-- The depth of the vertex `(a, b)` of triality `t`, where `a + 2 b = 3 n + t`. -/
def level (l : Vertex k) : ℕ :=
  (l.1.1.val + 2 * l.1.2.val) / 3 +
    max l.1.1.val ((l.1.1.val + 2 * l.1.2.val) / 3 + (l.1.1.val + 2 * l.1.2.val) % 3)

/-- The level is odd exactly when the triality is `1`. -/
theorem even_level_iff (l : Vertex k) : Even (level l) ↔ (l.1.1.val + 2 * l.1.2.val) % 3 = 0 := by
  have hl := l.2.2
  rw [Nat.even_iff, level]
  omega

/-- This function is the depth. -/
theorem isLevel_principalGraph (k : ℕ) : IsLevel (principalGraph k) level where
  base := by simp [level, principalGraph, PointedGraph.ofSimpleGraph]
  adj l m h := by
    have h := principalGraph_adj_ne_zero_iff.1 h
    have hl := l.2.2
    have hm := m.2.2
    unfold level
    omega
  down l hne := by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hl, hl'⟩ := l
    simp only at hl hl'
    have hne' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      obtain ⟨rfl, rfl⟩ := h
      exact hne rfl
    obtain ⟨c, d, hm, hm', h, hd⟩ : ∃ c d : ℕ, c + d ≤ k ∧ (c + 2 * d) % 3 ≤ 1 ∧
        ((c = a + 1 ∧ d = b) ∨ (c + 1 = a ∧ d = b + 1) ∨ (c = a ∧ d + 1 = b) ∨
          (a = c + 1 ∧ b = d) ∨ (a + 1 = c ∧ b = d + 1) ∨ (a = c ∧ b + 1 = d)) ∧
        (a + 2 * b) / 3 + max a ((a + 2 * b) / 3 + (a + 2 * b) % 3) =
          (c + 2 * d) / 3 + max c ((c + 2 * d) / 3 + (c + 2 * d) % 3) + 1 := by
      by_cases h0 : (a + 2 * b) % 3 = 0
      · obtain rfl | h : b = 0 ∨ 0 < b := by omega
        · exact ⟨a - 1, 1, by omega, by omega, by omega, by omega⟩
        · exact ⟨a, b - 1, by omega, by omega, by omega, by omega⟩
      · obtain rfl | h : a = 0 ∨ 0 < a := by omega
        · exact ⟨1, b - 1, by omega, by omega, by omega, by omega⟩
        · exact ⟨a - 1, b, by omega, by omega, by omega, by omega⟩
    exact ⟨⟨(⟨c, by omega⟩, ⟨d, by omega⟩), hm, hm'⟩, principalGraph_adj_ne_zero_iff.2 h, hd⟩

end Published2.SuThree
