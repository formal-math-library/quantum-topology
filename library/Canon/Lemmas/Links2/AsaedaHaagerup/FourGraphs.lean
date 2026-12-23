import Canon.Lemmas.Links2.Paragroup.Rows
import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.PrincipalGraph.PerronVectors
import Canon.Published2.AsaedaHaagerup.FourGraphs

/-!
# The four graphs of the Asaeda–Haagerup subfactor

## Main results

* `Published2.AsaedaHaagerup.card_edge`: the vertical edges.
* `Published2.AsaedaHaagerup.isSimple_fourGraphs`: there are no multiple edges.
* `Published2.AsaedaHaagerup.beta_facts`, `Published2.AsaedaHaagerup.sqrt_facts`: the number `β` and
  square roots that occur in the connection.
* `Published2.AsaedaHaagerup.sum_sq_eq_one`: a row of a biunitary connection has norm one.
-/

open Published2.PointedGraph Published2.Paragroup
open scoped ComplexConjugate Matrix

namespace Published2.AsaedaHaagerup

/-- The number of vertical edges. -/
theorem card_edge (v : Fin 15) (w : Fin 12) : Fintype.card (fourGraphs.Edge v w) =
    ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]] v w := by
  refine (graphPair.card_edge_fourGraphs weight_pos v w).trans ?_
  revert v w
  decide

/-- The sides of the vertices of the first graph. -/
theorem side_eq (v : Fin 15) : fourGraphs.upper.side v =
    ![false, true, false, true, false, true, false, true, false, true, false, false, true, false,
      false] v := by
  have h := IsLevel.mem_oddVertices (G := PointedGraph.asaedaHaagerup)
    (l := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 8]) ⟨rfl, by decide, by decide⟩ v
  have h1 : fourGraphs.upper.side v = true ↔ v ∈ oddVertices PointedGraph.asaedaHaagerup :=
    @decide_eq_true_iff _ (Classical.propDecidable _)
  rw [Bool.eq_iff_iff, h1, h]
  clear h h1
  revert v
  decide

/-- The four graphs have no multiple edges. -/
theorem isSimple_fourGraphs : fourGraphs.IsSimple where
  upper a b := by revert a b; exact (by decide : ∀ a b, PointedGraph.asaedaHaagerup.adj a b ≤ 1)
  lower a b := by revert a b; exact (by decide : ∀ a b, PointedGraph.asaedaHaagerupDual.adj a b ≤ 1)
  vertical a c := by rw [card_edge]; revert a c; decide

/-- Facts on the number `β`. -/
theorem beta_facts : beta ^ 4 = 5 * beta ^ 2 - 2 ∧ 4 < beta ^ 2 ∧ 0 < beta := by
  have h1 : √17 ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : 4 < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : beta ^ 2 = (5 + √17) / 2 := Real.sq_sqrt (by positivity)
  exact ⟨by linear_combination (beta ^ 2 + (5 + √17) / 2 - 5) * h3 + h1 / 4, by linarith,
    Real.sqrt_pos.2 (by positivity)⟩

/-- Square roots in the values of the connection. -/
theorem sqrt_facts : √(beta ^ 2 - 2) ^ 2 = beta ^ 2 - 2 ∧ √(beta ^ 2 - 1) ^ 2 = beta ^ 2 - 1 ∧
    √(beta ^ 2 + 1) ^ 2 = beta ^ 2 + 1 ∧ √(2 * beta ^ 2 - 1) ^ 2 = 2 * beta ^ 2 - 1 ∧
    √(beta ^ 2 - 2) * √(2 * beta ^ 2 - 1) = beta ^ 2 := by
  obtain ⟨h, h4, h0⟩ := beta_facts
  refine ⟨Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith), ?_⟩
  rw [← Real.sqrt_mul (by linarith),
    show (beta ^ 2 - 2) * (2 * beta ^ 2 - 1) = (beta ^ 2) ^ 2 by linear_combination h,
    Real.sqrt_sq (sq_nonneg beta)]

/-- Numbers that are not zero. -/
theorem ne_facts : beta ≠ 0 ∧ beta ^ 2 - 1 ≠ 0 ∧ beta ^ 2 - 2 ≠ 0 ∧ 2 * beta ^ 2 - 1 ≠ 0 ∧
    √(2 * beta ^ 2 - 1) ≠ 0 ∧ beta ^ 2 + 1 ≠ 0 ∧ 3 * beta ^ 2 - 2 ≠ 0 := by
  obtain ⟨h, h4, h0⟩ := beta_facts
  exact ⟨h0.ne', by linarith, by linarith, by linarith, (Real.sqrt_pos.2 (by linarith)).ne',
    by linarith, by linarith⟩

/-- The rows of a biunitary connection that is given by real values `g` on the cells whose upper left
corner is even have norm one. -/
theorem sum_sq_eq_one {g : Fin 15 → Fin 15 → Fin 12 → Fin 12 → ℝ}
    (h : (FourGraphs.Connection.renormalized (Γ := fourGraphs)
      fun a b c d _ _ _ _ => (g a b c d : ℂ)).IsBiunitary) (a : Fin 15) (c d : Fin 12)
    (hq : fourGraphs.upper.side a = false ∧ Fintype.card (fourGraphs.Edge a c) ≠ 0 ∧
      PointedGraph.asaedaHaagerupDual.adj c d ≠ 0) :
    ∑ b, (PointedGraph.asaedaHaagerup.adj a b * Fintype.card (fourGraphs.Edge b d) : ℝ) *
      g a b c d ^ 2 = 1 := by
  obtain ⟨ha, hm, hl⟩ := hq
  obtain ⟨m⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hm)
  have h1 := (FourGraphs.block_mul_conjTranspose_apply _ (fun a b c d =>
    if fourGraphs.upper.side a = false then (g a b c d : ℂ) else
      (√(fourGraphs.upperWeight b * fourGraphs.lowerWeight c /
        (fourGraphs.upperWeight a * fourGraphs.lowerWeight d)) : ℝ) * conj (g b a d c : ℂ))
    (fun _ _ _ _ _ _ _ _ => rfl) a d ⟨c, m, ⟨0, Nat.pos_of_ne_zero hl⟩⟩
    ⟨c, m, ⟨0, Nat.pos_of_ne_zero hl⟩⟩).symm.trans
    ((congrFun (congrFun (h.block_mul_conjTranspose a d) _) _).trans (Matrix.one_apply_eq _))
  simp only [ha, if_true, Complex.conj_ofReal, ← sq] at h1
  exact_mod_cast h1

end Published2.AsaedaHaagerup
