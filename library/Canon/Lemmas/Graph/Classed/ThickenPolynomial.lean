import Canon.Lemmas.Graph.Classed.Calculus
import Canon.Lemmas.Graph.Classed.Move
import Canon.Lemmas.Graph.Classed.Thicken
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp

/-!
# The Tutte polynomial of thickened graphs as a polynomial in the classes

Let `(P, F)` be the weights of a list `L` of uniform moves at a point `(a, b)` of a field, with
`F ≠ 0`, `b ≠ 1`, and let `b' = 1 + (b - 1) * P / F ≠ 0` be the second coordinate of the point
of the hyperbola at which the moved edges sit. For a multigraph `G` with classes of edges the
Tutte sum of `G` over the polynomials in one variable `X c` for each class, with the weights
`((b' * X c - 1) / (b - 1), 1)` on the edges of class `c`, is a polynomial `p` of degree at most
the number of edges in each variable such that

* the value at `(a, b)` of the Tutte polynomial of the graph with every edge of class `c`
  replaced by `j c + 1` parallel edges and then moved by `L` is a power of `F` times the value
  of `p` at `(b' ^ j c)`;
* the Tutte sum of `G` with the weights `(ρ c, 1)` is the value of `p` at
  `((1 + (b - 1) * ρ c) / b')`.

This is `Graph.Classed.exists_mvPolynomial_thicken`: the values of the Tutte polynomial on the
thickened graphs are the values of one polynomial on a grid of powers of `b'`, from which the
Tutte sum with any weights of the classes is interpolated.
-/

namespace Graph

open MvPolynomial

variable {K : Type*} [Field K] {r : ℕ}

/-- **The polynomial of the thickenings.** Let `(P, F)` be the weights of a list `L` of uniform
moves, `F ≠ 0`, `b ≠ 1` and `b' = 1 + (b - 1) * P / F ≠ 0`. For a multigraph `G` with classes
there is a polynomial `p` in one variable for each class, of degree at most the number of edges
in each, such that the value at `(a, b)` of the Tutte polynomial of the graph with every edge
of class `c` replaced by `j c + 1` parallel edges and then moved by `L` is a power of `F` times
the value of `p` at `(b' ^ j c)`, and the Tutte sum of `G` with the weights `(ρ c, 1)` is the
value of `p` at `((1 + (b - 1) * ρ c) / b')`. -/
theorem Classed.exists_mvPolynomial_thicken (a b : K) (hb : b ≠ 1) (L : List (Bool × ℕ))
    (hF : (moveWeight a b L).2 ≠ 0)
    (hb' : 1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2 ≠ 0) (G : Classed r) :
    ∃ p : MvPolynomial (Fin r) K, (∀ c, p.degreeOf c ≤ G.2.length) ∧
      (∀ j : Fin r → ℕ,
        aeval ![a, b]
            (Code.toGraph ((G.thicken fun c => j c + 1).move L).edges).tuttePolynomialB =
          (moveWeight a b L).2 ^
              ((List.range G.2.length).map fun i => G.weight (fun c => j c + 1) i).sum *
            MvPolynomial.eval (fun c =>
              (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2) ^ j c) p) ∧
      ∀ ρ : Fin r → K,
        MvPolynomial.eval (fun c => (1 + (b - 1) * ρ c) /
            (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2)) p =
          tutteSum a b G.edges (G.weight fun c => (ρ c, 1)) := by
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  refine ⟨tutteSum (C a) (C b) G.edges (G.weight fun c =>
    ((C (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2) * X c - 1) * C (b - 1)⁻¹, 1)),
    fun c => ?_, fun j => ?_, fun ρ => ?_⟩
  · rw [← G.length_edges]
    refine degreeOf_tutteSum_le c a b G.edges _ (fun i => ?_) (fun i => ?_)
    · rw [Classed.map_weight Prod.fst rfl]
      rcases G.weight_eq_or (fun c' => (C (1 + (b - 1) * (moveWeight a b L).1 /
        (moveWeight a b L).2) * X c' - 1) * C (b - 1)⁻¹) i with ⟨c', h⟩ | h
      · rw [h]
        refine (degreeOf_mul_C_le _ c _).trans ((degreeOf_sub_le c _ _).trans (max_le ?_ ?_))
        · refine (degreeOf_C_mul_le _ c _).trans ?_
          rw [degreeOf_X]
          split_ifs <;> omega
        · rw [degreeOf_one]
          exact Nat.zero_le 1
      · rw [h, degreeOf_one]
        exact Nat.zero_le 1
    · rw [Classed.map_weight Prod.snd rfl]
      rcases G.weight_eq_or (fun _ => (1 : MvPolynomial (Fin r) K)) i with ⟨c', h⟩ | h
      all_goals
        rw [h, degreeOf_one]
        exact Nat.zero_le 1
  · rw [Classed.aeval_tuttePolynomialB_move, Classed.eval_tutteSum_weight,
      tutteSum_congr a b _ (w' := (G.thicken fun c => j c + 1).weight fun _ => moveWeight a b L)
        fun i hi => (Classed.weight_of_lt _ (fun _ => moveWeight a b L)
          (Classed.length_edges _ ▸ hi)).symm,
      Classed.tutteSum_thicken, ← G.prod_weight_pow, ← tutteSum_mul]
    refine tutteSum_congr a b _ fun i hi => ?_
    have hi' : i < G.2.length := G.length_edges ▸ hi
    rw [G.weight_of_lt _ hi', G.weight_of_lt _ hi', G.weight_of_lt _ hi', Nat.add_sub_cancel]
    have h2 := iterate_parWeight_snd b (moveWeight a b L) (j (G.2[i]).2)
    have h1 := iterate_parWeight_add b (moveWeight a b L) (j (G.2[i]).2)
    have e : (moveWeight a b L).2 + (b - 1) * (moveWeight a b L).1 = (moveWeight a b L).2 *
        (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2) := by
      field_simp
    rw [h2, e, mul_pow] at h1
    refine Prod.ext ?_ ?_
    · change _ = (moveWeight a b L).2 ^ (j (G.2[i]).2 + 1) * eval _ ((C (1 + (b - 1) *
        (moveWeight a b L).1 / (moveWeight a b L).2) * X (G.2[i]).2 - 1) * C (b - 1)⁻¹)
      rw [eval_mul, eval_sub, eval_mul, eval_C, eval_X, eval_C, map_one, ← pow_succ']
      exact eq_mul_sub_one_mul_inv hb h1
    · change _ = (moveWeight a b L).2 ^ (j (G.2[i]).2 + 1) * eval _ 1
      rw [map_one, mul_one]
      exact h2
  · rw [Classed.eval_tutteSum_weight]
    congr 2
    funext c
    refine Prod.ext ?_ (map_one _)
    change eval _ ((C (1 + (b - 1) * (moveWeight a b L).1 / (moveWeight a b L).2) * X c - 1) *
      C (b - 1)⁻¹) = ρ c
    rw [eval_mul, eval_sub, eval_mul, eval_C, eval_X, eval_C, map_one, mul_div_cancel₀ _ hb',
      add_sub_cancel_left, mul_comm, inv_mul_cancel_left₀ hb1]

end Graph
