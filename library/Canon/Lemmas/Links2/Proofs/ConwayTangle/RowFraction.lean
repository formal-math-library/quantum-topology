/-
The fraction of a row of rational tangles is the sum of their fractions.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Determinant

/-!
# The fraction of a row of rational tangles

The proofs record the fraction of a row of rational tangles as a pair of integers, a numerator and
a denominator.  Officially it is the sum of the fractions of the tangles as rational numbers; for
the Montesinos link `M(e; r₁, …, rₖ)` this is `e + r₁ + ⋯ + rₖ`.

## Main results

* `Published2.Links.ConwayTangle.rowFraction_eq_sum`: the quotient of the pair is the sum of the
  quotients.
* `Published2.Links.ConwayTangle.rowFraction_montesinosRow`: the row of a Montesinos link.
-/

open Canon.RowBracket (montesinosRow rowFraction)

namespace Published2.Links.ConwayTangle

/-- The denominator of a row is the product of the denominators of its tangles. -/
theorem rowFraction_snd (ls : List (List ℤ)) :
    (rowFraction ls).2 = (ls.map fun l => (Diagram.fraction l).2).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons, List.prod_cons, ← ih]; rfl

/-- The fraction of a row of tangles, none of which has the fraction `1/0`, is the sum of the
fractions of the tangles. -/
theorem rowFraction_eq_sum {ls : List (List ℤ)} (h : ∀ l ∈ ls, (Diagram.fraction l).2 ≠ 0) :
    ((rowFraction ls).1 : ℚ) / (rowFraction ls).2 =
      (ls.map fun l => ((Diagram.fraction l).1 : ℚ) / (Diagram.fraction l).2).sum := by
  induction ls with
  | nil => simp [rowFraction]
  | cons l ls ih =>
    rw [List.forall_mem_cons] at h
    have h1 : ((Diagram.fraction l).2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h.1
    have h2 : ((rowFraction ls).2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 <| by
      rw [rowFraction_snd]
      exact List.prod_ne_zero fun h0 => by
        obtain ⟨l', hl', e⟩ := List.mem_map.1 h0
        exact h.2 l' hl' e
    rw [List.map_cons, List.sum_cons, ← ih h.2, div_add_div _ _ h1 h2]
    simp only [rowFraction, List.foldr_cons]
    push_cast
    ring

/-- The fraction of the row of the Montesinos link `M(e; r₁, …, rₖ)` is `e + r₁ + ⋯ + rₖ`. -/
theorem rowFraction_montesinosRow (e : ℤ) (r : List ℚ) :
    ((rowFraction (montesinosRow e r)).1 : ℚ) / (rowFraction (montesinosRow e r)).2 =
      e + r.sum := by
  have hx : ∀ x : ℚ, (Diagram.fraction (Diagram.continuedFraction x)).2 ≠ 0 ∧
      ((Diagram.fraction (Diagram.continuedFraction x)).1 : ℚ) /
        (Diagram.fraction (Diagram.continuedFraction x)).2 = x := fun x => by
    rcases Diagram.fraction_continuedFraction x with h | h <;> rw [h]
    · exact ⟨by simp, by simp [Rat.num_div_den]⟩
    · exact ⟨by simp, by simp [neg_div_neg_eq, Rat.num_div_den]⟩
  rw [rowFraction_eq_sum, montesinosRow, List.map_append, List.sum_append, List.map_map, add_comm]
  · congr 1
    · simp [Diagram.fraction]
    · exact congrArg List.sum ((List.map_congr_left fun x _ => (hx x).2).trans (List.map_id r))
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
      exact (hx x).1
    · rw [List.mem_singleton.1 hl]
      simp [Diagram.fraction]

end Published2.Links.ConwayTangle
