import Canon.Lemmas.Links2.Haagerup.Pair
import Canon.Lemmas.Links2.Paragroup.Rows
import Canon.Published2.Haagerup.Connection

/-!
# Biunitarity of the connection of the Haagerup subfactor

The values of the connection satisfy the orthogonality relations.

## Main results

* `Published2.Haagerup.isBiunitary_connection`: the connection is biunitary.
-/

open Published2.PointedGraph Published2.Paragroup
open scoped ComplexConjugate

namespace Published2.Haagerup

/-- The values of the connection. -/
theorem cells : (cellValue 0 1 1 0 = 1 ∧ cellValue 0 1 1 2 = 1 ∧ cellValue 2 1 1 0 = 1 ∧
      cellValue 2 3 3 5 = 1 ∧ cellValue 2 3 3 4 = 1 ∧ cellValue 6 5 7 4 = 1 ∧
      cellValue 9 8 6 4 = 1) ∧
    (cellValue 2 1 1 2 = -1 / (index - 1 : ℝ) ∧ cellValue 2 3 3 2 = 1 / (index - 1 : ℝ)) ∧
    (cellValue 2 1 3 2 = (√index * √(index - 2) / (index - 1) : ℝ) ∧
      cellValue 2 3 1 2 = (√index * √(index - 2) / (index - 1) : ℝ)) ∧
    (cellValue 4 3 3 4 = (1 / √(index - 1) : ℝ) ∧ cellValue 7 3 3 4 = (1 / √(index - 1) : ℝ)) ∧
    (cellValue 4 5 6 4 = (-1 / √(index - 1) : ℝ) ∧ cellValue 7 8 7 4 = (-1 / √(index - 1) : ℝ)) ∧
    (cellValue 4 3 6 4 = (√(index - 2) / √(index - 1) : ℝ) ∧
      cellValue 4 5 3 4 = (√(index - 2) / √(index - 1) : ℝ) ∧
      cellValue 7 3 7 4 = (√(index - 2) / √(index - 1) : ℝ) ∧
      cellValue 7 8 3 4 = (√(index - 2) / √(index - 1) : ℝ)) ∧
    (cellValue 7 3 3 2 = (-√(index - 4) + √(8 - index) * Complex.I) / 2 ∧
      cellValue 7 3 3 5 = (-√(index - 1) - √(5 - index) * Complex.I) / 2) ∧
    (cellValue 4 3 3 2 = conj (cellValue 7 3 3 2) ∧
      cellValue 4 3 3 5 = conj (cellValue 7 3 3 5)) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The two phases of the connection. -/
theorem cell_sums : cellValue 7 3 3 2 * conj (cellValue 7 3 3 2) = 1 ∧
    cellValue 7 3 3 5 * conj (cellValue 7 3 3 5) = 1 ∧
    √(index - 1) * (cellValue 7 3 3 2 + conj (cellValue 7 3 3 2)) = -1 ∧
    cellValue 7 3 3 5 + conj (cellValue 7 3 3 5) = -√(index - 1) ∧
    cellValue 7 3 3 2 * conj (cellValue 7 3 3 5) + conj (cellValue 7 3 3 2) * cellValue 7 3 3 5 =
      4 - index := by
  obtain ⟨-, -, -, -, -, -, ⟨x1, x2⟩, -, -⟩ := cells
  obtain ⟨he, hf, ht, hg, het, hfg⟩ := sqrt_facts
  have hI := Complex.I_sq
  rw [x1, x2]
  simp only [map_div₀, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination he / 4 + hf / 4 - (√(8 - index) : ℂ) ^ 2 / 4 * hI
  · linear_combination ht / 4 + hg / 4 - (√(5 - index) : ℂ) ^ 2 / 4 * hI
  · linear_combination -het
  · ring
  · linear_combination het / 2 - hfg / 2 + (√(8 - index) : ℂ) * √(5 - index) / 2 * hI

/-- The pairs of paths down and right with the same ends that start at an even vertex of the
principal graph: their common ends and their corners. -/
def evenRows : List (Fin 10 × Fin 8 × Fin 8 × Fin 8) :=
  [(0, 0, 1, 1), (0, 2, 1, 1), (2, 0, 1, 1), (2, 2, 1, 1), (2, 2, 1, 3), (2, 2, 3, 1),
    (2, 2, 3, 3), (2, 4, 3, 3), (2, 5, 3, 3), (4, 2, 3, 3), (4, 4, 3, 3), (4, 4, 3, 6),
    (4, 4, 6, 3), (4, 4, 6, 6), (4, 5, 3, 3), (6, 4, 7, 7), (7, 2, 3, 3), (7, 4, 3, 3),
    (7, 4, 3, 7), (7, 4, 7, 3), (7, 4, 7, 7), (7, 5, 3, 3), (9, 4, 6, 6)]

/-- The pairs of paths down and right with the same ends that start at an odd vertex of the
principal graph: their common ends and their corners. -/
def oddRows : List (Fin 10 × Fin 8 × Fin 8 × Fin 8) :=
  [(1, 1, 0, 0), (1, 1, 0, 2), (1, 1, 2, 0), (1, 1, 2, 2), (1, 3, 2, 2), (3, 1, 2, 2),
    (3, 3, 2, 2), (3, 3, 2, 4), (3, 3, 2, 5), (3, 3, 4, 2), (3, 3, 4, 4), (3, 3, 4, 5),
    (3, 3, 5, 2), (3, 3, 5, 4), (3, 3, 5, 5), (3, 6, 4, 4), (3, 7, 4, 4), (5, 3, 4, 4),
    (5, 6, 4, 4), (5, 7, 4, 4), (8, 3, 4, 4), (8, 6, 4, 4), (8, 7, 4, 4)]

/-- The rows of the values of the connection are orthonormal. -/
theorem rows : ∀ q ∈ evenRows,
    ∑ b, (PointedGraph.haagerup.adj q.1 b * Fintype.card (pair.perronFourGraphs.Edge b q.2.1) : ℂ) *
      (cellValue q.1 b q.2.2.1 q.2.1 * conj (cellValue q.1 b q.2.2.2 q.2.1)) =
      if q.2.2.1 = q.2.2.2 then 1 else 0 := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨r3, r4⟩, ⟨s1, s2, s3, s4⟩,
    ⟨x1, x2⟩, x3, x4⟩ := cells
  obtain ⟨y1, y2, -, -, -⟩ := cell_sums
  obtain ⟨h, h4, h5⟩ := index_facts
  have hu : (√index : ℂ) ^ 2 = index := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ index))
  have hv : (√(index - 2) : ℂ) ^ 2 = index - 2 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ index - 2))
  have ht : (√(index - 1) : ℂ) ^ 2 = index - 1 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ index - 1))
  have hi : ((index : ℂ) - 1) * ((index : ℂ) - 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (by linarith : index - 1 ≠ 0))
  have hj : (√(index - 1) : ℂ) * (√(index - 1) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne')
  simp only [evenRows, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, PointedGraph.haagerup_adj_eq_table, card_edge]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    simp [Fin.sum_univ_succ, o1, o2, o3, o4, o5, o6, o7, p1, p2, q1, q2, r1, r2, r3, r4, s1, s2, s3,
      s4, x3, x4, y1, y2, div_eq_mul_inv]
  all_goals
    first
    | ring1
    | linear_combination ((index : ℂ) - 1)⁻¹ ^ 2 * (√(index - 2) : ℂ) ^ 2 * hu +
        ((index : ℂ) - 1)⁻¹ ^ 2 * index * hv + (((index : ℂ) - 1) * ((index : ℂ) - 1)⁻¹ + 1) * hi
    | linear_combination (√(index - 1) : ℂ)⁻¹ ^ 2 * hv - (√(index - 1) : ℂ)⁻¹ ^ 2 * ht +
        ((√(index - 1) : ℂ) * (√(index - 1) : ℂ)⁻¹ + 1) * hj
    | linear_combination y1
    | linear_combination y2

/-- The rows of the mirrored values are orthonormal with the weights. -/
theorem cols : ∀ q ∈ oddRows,
    ∑ b, (PointedGraph.haagerup.adj q.1 b * Fintype.card (pair.perronFourGraphs.Edge b q.2.1) : ℂ) *
      (pair.perronFourGraphs.upperWeight b *
        (conj (cellValue b q.1 q.2.1 q.2.2.1) * cellValue b q.1 q.2.1 q.2.2.2)) =
      if q.2.2.1 = q.2.2.2 then (pair.perronFourGraphs.upperWeight q.1 *
        pair.perronFourGraphs.lowerWeight q.2.1 / pair.perronFourGraphs.lowerWeight q.2.2.1 : ℂ)
      else 0 := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨r3, r4⟩, ⟨s1, s2, s3, s4⟩,
    -, x3, x4⟩ := cells
  obtain ⟨y1, y2, y3, y4, y5⟩ := cell_sums
  obtain ⟨h, h4, h5⟩ := index_facts
  have hu : (√index : ℂ) ^ 2 = index := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ index))
  have hv : (√(index - 2) : ℂ) ^ 2 = index - 2 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ index - 2))
  have ht : (√(index - 1) : ℂ) ^ 2 = index - 1 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ index - 1))
  have hi : ((index : ℂ) - 1) * ((index : ℂ) - 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (by linarith : index - 1 ≠ 0))
  have hj : (√(index - 1) : ℂ) * (√(index - 1) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne')
  have hk : (index : ℂ) * (index : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (by linarith : index ≠ 0))
  have hm : ((index : ℂ) - 2) * ((index : ℂ) - 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (by linarith : index - 2 ≠ 0))
  have hx : (index : ℂ) ^ 2 = 5 * index - 3 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h
  simp only [oddRows, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, PointedGraph.haagerup_adj_eq_table, card_edge, upperWeight_eq, lowerWeight_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
    simp [Fin.sum_univ_succ, o1, o2, o3, o4, o5, o6, o7, p1, p2, q1, q2, r1, r2, r3, r4, s1, s2, s3,
      s4, x3, x4]
  all_goals
    clear o1 o2 o3 o4 o5 o6 o7 p1 p2 q1 q2 r1 r2 r3 r4 s1 s2 s3 s4 x3 x4
    try simp only [div_eq_mul_inv]
    generalize cellValue 7 3 3 2 = ρ at *
    generalize cellValue 7 3 3 5 = τ at *
    generalize conj ρ = ρ' at *
    generalize conj τ = τ' at *
    generalize ((index : ℂ) - 1)⁻¹ = i at *
    generalize ((index : ℂ) - 2)⁻¹ = m at *
    generalize (index : ℂ)⁻¹ = k at *
    generalize (√(index - 1) : ℂ)⁻¹ = j at *
    generalize (√(index - 1) : ℂ) = t at *
    generalize (√(index - 2) : ℂ) = v at *
    generalize (√index : ℂ) = u at *
    generalize (index : ℂ) = x at *
    first
    | linear_combination -hu
    | linear_combination -hi
    | linear_combination i * hi - hi - i * hu
    | linear_combination u ^ 2 * v ^ 2 * i * hi + u ^ 2 * i * hv
    | linear_combination i * hi + 2 * (x - 1) * y1 - (x - 2) ^ 2 * i * hu + i * (1 - x) * hx -
        2 * (x - 1) * hi
    | linear_combination hi - j * (ρ + ρ') * ht + t * (ρ + ρ') * hj + y3
    | linear_combination hi + (x - 1) * y5 - hx
    | linear_combination -2 * j ^ 2 * ht + 2 * (t * j + 1) * hj - (x - 2) ^ 2 * k * hu -
        (x - 2) ^ 2 * hk - hx
    | linear_combination (x - 1) * j * y4 - (x - 1) * hj
    | linear_combination 2 * (x - 1) * y2 - (x - 2) ^ 2 * m * hu - x * (x - 2) * hm - hx
    | linear_combination -j ^ 2 * v ^ 2 * ht + v ^ 2 * (t * j + 1) * hj + hv - (x - 2) * k * hu -
        (x - 2) * hk
    | linear_combination -j ^ 2 * ht + (t * j + 1) * hj - k * hu - hk
    | linear_combination -k * hu - hk

/-- The connection of the Haagerup subfactor is biunitary. -/
theorem isBiunitary_connection : connection.IsBiunitary := by
  have hlow (c d) : pair.perronFourGraphs.lower.adj c d = PointedGraph.haagerupDual.adj c d := rfl
  have hup (c d) : pair.perronFourGraphs.upper.adj c d = PointedGraph.haagerup.adj c d := rfl
  refine FourGraphs.isBiunitary_renormalized isSimple_perronFourGraphs cellValue (fun a d => ?_)
    (fun a d c c' ha h h' => ?_) fun a d c c' ha h h' => ?_
  · simp only [hlow, hup, card_edge]
    revert a d
    decide
  · refine rows (a, d, c, c') ?_
    simp only [side_eq, hlow, card_edge, PointedGraph.haagerupDual_adj_eq_table] at ha h h'
    revert a d c c'
    decide +kernel
  · refine cols (a, d, c, c') ?_
    simp only [side_eq, hlow, card_edge, PointedGraph.haagerupDual_adj_eq_table] at ha h h'
    revert a d c c'
    decide +kernel

end Published2.Haagerup
