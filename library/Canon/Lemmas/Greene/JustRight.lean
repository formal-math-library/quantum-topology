/-
The classification of just right standard bases of linear lattices.
-/
import Canon.Lemmas.Greene.JustRightPath
import Canon.Lemmas.Greene.JustRightTriangle

/-!
# All vectors just right

The structural propositions of Section 6 of Greene's paper on the lens space realisation problem
together: a connected just right standard basis belongs to one of eleven families.

## Main statements

* `Greene.JustRight.IsIntersectionGraph.justRightShape`: Propositions 6.2, 6.4 and 6.5.
-/

namespace Greene.JustRight.IsIntersectionGraph

variable {low : ℕ → ℕ} {n : ℕ}

/-- **Greene, Section 6.** A just right standard basis with connected intersection graph is in one
of the three families with a triangle, the five with a vector with two smaller neighbours, or the
three others. -/
theorem justRightShape (h : IsIntersectionGraph low n)
    (hconn : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → Reach low n a b) :
    ((IsTriangleShape₁ low n ∨ IsTriangleShape₂ low n ∨ IsTriangleShape₃ low n) ∨
      (IsJoinShape₁ low n ∨ IsJoinShape₂ low n ∨ IsJoinShape₃ low n ∨ IsJoinShape₄ low n ∨
        IsJoinShape₅ low n)) ∨
      ((∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) ∨ IsTailShape low n ∨ IsExpandedShape low n) := by
  by_cases htri : ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n → Adj low a b → Adj low a c →
      Adj low b c → False
  · by_cases huniq : ∀ j a b, j ≤ n → 1 ≤ a → a < j → 1 ≤ b → b < j → Adj low j a → Adj low j b →
        a = b
    · exact Or.inr (h.uniqueNeighbourShape hconn htri huniq)
    · simp only [not_forall] at huniq
      obtain ⟨j, a, b, hjn, ha, haj, hb, hbj, hja, hjb, hab⟩ := huniq
      exact Or.inl (Or.inr (h.joinShape htri hjn ha haj hb hbj hab hja hjb))
  · simp only [not_forall] at htri
    obtain ⟨a, b, c, ha, hab, hbc, hcn, e1, e2, e3, -⟩ := htri
    exact Or.inl (Or.inl (h.triangleShape hconn ha hab hbc hcn e1 e2 e3))

end Greene.JustRight.IsIntersectionGraph
