/-
The pieces over a subset of the real line.
-/
import Canon.Lemmas.Port.Topology.SurfaceTree.Pieces
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue

/-!
# The pieces over a subset of the real line

A path on the real line takes all values between its ends, so points on two sides of a point that
is left out lie in different pieces.

## Main results

* `Published3.BassSerre.exists_eq_of_mem_Icc`: a path takes the values between its ends.
* `Published3.BassSerre.of_ne_of_lt`: pieces on two sides of a point that is left out.
-/

open Set

namespace Published3.BassSerre

/-- A path on the real line takes all values between its ends. -/
theorem exists_eq_of_mem_Icc {a b c : ℝ} (γ : Path a b) (h : c ∈ uIcc a b) : ∃ t, γ t = c := by
  have := intermediate_value_uIcc (a := (0 : unitInterval)) (b := 1) γ.continuous.continuousOn
  rw [γ.source, γ.target] at this
  exact (this h).imp fun _ => And.right

/-- Points of the real line on two sides of a point that is left out lie in different pieces. -/
theorem of_ne_of_lt {x₀ a b c : ℝ} {W : Set ℝ} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∉ W)
    (h : c ∈ uIcc a b) (p : Path.Homotopic.Quotient x₀ a) (q : Path.Homotopic.Quotient x₀ b) :
    Port.Piece.of ha p ≠ Port.Piece.of hb q := by
  intro he
  obtain ⟨η, hη, -⟩ := Port.Piece.of_eq_of_iff.1 he
  obtain ⟨t, ht⟩ := exists_eq_of_mem_Icc η h
  exact hc (ht ▸ hη t)

end Published3.BassSerre
