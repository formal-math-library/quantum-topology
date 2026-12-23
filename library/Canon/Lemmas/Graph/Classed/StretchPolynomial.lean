import Canon.Lemmas.Graph.Classed.Calculus
import Canon.Lemmas.Graph.Classed.Move
import Canon.Lemmas.Graph.Classed.Stretch
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp

/-!
# The Tutte polynomial of stretched graphs as a polynomial in the classes

Let `(P, F)` be the weights of a list `L` of uniform moves at a point `(a, b)` of a field, with
`P ≠ 0`, `a ≠ 1`, and let `a' = 1 + (a - 1) * F / P ≠ 0` be the first coordinate of the point of
the hyperbola at which the moved edges sit. For a multigraph `G` with classes of edges the Tutte
sum of `G` over the polynomials in one variable `X c` for each class, with the weights
`(1, (a' * X c - 1) / (a - 1))` on the edges of class `c`, is a polynomial `p` of degree at most
the number of edges in each variable such that

* the value at `(a, b)` of the Tutte polynomial of the graph with every edge of class `c`
  replaced by a path of `j c + 1` edges and then moved by `L` is a power of `P` times the value
  of `p` at `(a' ^ j c)`;
* the Tutte sum of `G` with nonzero weights `(ρ c, 1)` is the product of the `ρ` of the edges
  times the value of `p` at `((1 + (a - 1) / ρ c) / a')`.

This is `Graph.Classed.exists_mvPolynomial_stretch`, the twin of
`Graph.Classed.exists_mvPolynomial_thicken` for paths.
-/

namespace Graph

open MvPolynomial

variable {K : Type*} [Field K] {r : ℕ}

/-- **The polynomial of the stretches.** Let `(P, F)` be the weights of a list `L` of uniform
moves, `P ≠ 0`, `a ≠ 1` and `a' = 1 + (a - 1) * F / P ≠ 0`. For a multigraph `G` with classes
there is a polynomial `p` in one variable for each class, of degree at most the number of edges
in each, such that the value at `(a, b)` of the Tutte polynomial of the graph with every edge
of class `c` replaced by a path of `j c + 1` edges and then moved by `L` is a power of `P`
times the value of `p` at `(a' ^ j c)`, and the Tutte sum of `G` with nonzero weights
`(ρ c, 1)` is the product of the `ρ` of the edges times the value of `p` at
`((1 + (a - 1) / ρ c) / a')`. -/
theorem Classed.exists_mvPolynomial_stretch (a b : K) (ha : a ≠ 1) (L : List (Bool × ℕ))
    (hP : (moveWeight a b L).1 ≠ 0)
    (ha' : 1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1 ≠ 0) (G : Classed r) :
    ∃ p : MvPolynomial (Fin r) K, (∀ c, p.degreeOf c ≤ G.2.length) ∧
      (∀ j : Fin r → ℕ,
        aeval ![a, b]
            (Code.toGraph ((G.stretch fun c => j c + 1).move L).edges).tuttePolynomialB =
          (moveWeight a b L).1 ^
              ((List.range G.2.length).map fun i => G.weight (fun c => j c + 1) i).sum *
            MvPolynomial.eval (fun c =>
              (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1) ^ j c) p) ∧
      ∀ ρ : Fin r → K, (∀ c, ρ c ≠ 0) →
        ((List.range G.2.length).map fun i => G.weight ρ i).prod *
            MvPolynomial.eval (fun c => (1 + (a - 1) / ρ c) /
              (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1)) p =
          tutteSum a b G.edges (G.weight fun c => (ρ c, 1)) := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  refine ⟨tutteSum (C a) (C b) G.edges (G.weight fun c =>
    (1, (C (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1) * X c - 1) * C (a - 1)⁻¹)),
    fun c => ?_, fun j => ?_, fun ρ hρ => ?_⟩
  · rw [← G.length_edges]
    refine degreeOf_tutteSum_le c a b G.edges _ (fun i => ?_) (fun i => ?_)
    · rw [Classed.map_weight Prod.fst rfl]
      rcases G.weight_eq_or (fun _ => (1 : MvPolynomial (Fin r) K)) i with ⟨c', h⟩ | h
      all_goals
        rw [h, degreeOf_one]
        exact Nat.zero_le 1
    · rw [Classed.map_weight Prod.snd rfl]
      rcases G.weight_eq_or (fun c' => (C (1 + (a - 1) * (moveWeight a b L).2 /
        (moveWeight a b L).1) * X c' - 1) * C (a - 1)⁻¹) i with ⟨c', h⟩ | h
      · rw [h]
        refine (degreeOf_mul_C_le _ c _).trans ((degreeOf_sub_le c _ _).trans (max_le ?_ ?_))
        · refine (degreeOf_C_mul_le _ c _).trans ?_
          rw [degreeOf_X]
          split_ifs <;> omega
        · rw [degreeOf_one]
          exact Nat.zero_le 1
      · rw [h, degreeOf_one]
        exact Nat.zero_le 1
  · rw [Classed.aeval_tuttePolynomialB_move, Classed.eval_tutteSum_weight,
      tutteSum_congr a b _ (w' := (G.stretch fun c => j c + 1).weight fun _ => moveWeight a b L)
        fun i hi => (Classed.weight_of_lt _ (fun _ => moveWeight a b L)
          (Classed.length_edges _ ▸ hi)).symm,
      Classed.tutteSum_stretch, ← G.prod_weight_pow, ← tutteSum_mul]
    refine tutteSum_congr a b _ fun i hi => ?_
    have hi' : i < G.2.length := G.length_edges ▸ hi
    rw [G.weight_of_lt _ hi', G.weight_of_lt _ hi', G.weight_of_lt _ hi', Nat.add_sub_cancel]
    have h1 := iterate_serWeight_fst a (moveWeight a b L) (j (G.2[i]).2)
    have h2 := iterate_serWeight_add a (moveWeight a b L) (j (G.2[i]).2)
    have e : (moveWeight a b L).1 + (a - 1) * (moveWeight a b L).2 = (moveWeight a b L).1 *
        (1 + (a - 1) * (moveWeight a b L).2 / (moveWeight a b L).1) := by
      field_simp
    rw [h1, e, mul_pow] at h2
    refine Prod.ext ?_ ?_
    · change _ = (moveWeight a b L).1 ^ (j (G.2[i]).2 + 1) * eval _ 1
      rw [map_one, mul_one]
      exact h1
    · change _ = (moveWeight a b L).1 ^ (j (G.2[i]).2 + 1) * eval _ ((C (1 + (a - 1) *
        (moveWeight a b L).2 / (moveWeight a b L).1) * X (G.2[i]).2 - 1) * C (a - 1)⁻¹)
      rw [eval_mul, eval_sub, eval_mul, eval_C, eval_X, eval_C, map_one, ← pow_succ']
      exact eq_mul_sub_one_mul_inv ha h2
  · rw [Classed.eval_tutteSum_weight, ← G.prod_univ_eq_prod_range fun i => G.weight ρ i,
      ← tutteSum_mul]
    refine tutteSum_congr a b _ fun i hi => ?_
    have hi' : i < G.2.length := G.length_edges ▸ hi
    rw [G.weight_of_lt _ hi', G.weight_of_lt _ hi', G.weight_of_lt _ hi']
    refine Prod.ext ?_ ?_
    · change ρ (G.2[i]).2 * eval _ 1 = ρ (G.2[i]).2
      rw [map_one, mul_one]
    · change ρ (G.2[i]).2 * eval _ ((C (1 + (a - 1) * (moveWeight a b L).2 /
        (moveWeight a b L).1) * X (G.2[i]).2 - 1) * C (a - 1)⁻¹) = 1
      rw [eval_mul, eval_sub, eval_mul, eval_C, eval_X, eval_C, map_one, mul_div_cancel₀ _ ha',
        add_sub_cancel_left, div_mul_eq_mul_div, mul_inv_cancel₀ ha1, mul_one_div_cancel (hρ _)]

end Graph
