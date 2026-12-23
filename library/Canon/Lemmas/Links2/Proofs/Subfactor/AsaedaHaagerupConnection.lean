import Canon.Lemmas.Links2.AsaedaHaagerup.Connection
import Canon.Lemmas.Links2.Proofs.Subfactor.AsaedaHaagerupGraphs
import Canon.Lemmas.Links2.Proofs.Subfactor.CellBlock
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable

/-!
# The Asaeda–Haagerup connection

The proofs give the connection of the Asaeda–Haagerup subfactor by tables over `ℤ[√17]`. It lies on
the official four graphs, and it is the official connection up to a gauge: the signs of three
vertical edges.

## Main results

* `Published2.Links.AsaedaHaagerup.upper_eq`, `Published2.Links.AsaedaHaagerup.lower_eq`,
  `Published2.Links.AsaedaHaagerup.edgeEquiv`: the four graphs agree.
* `Published2.Links.AsaedaHaagerup.act_gauge_connection`: the connections agree up to the gauge
  `Published2.Links.AsaedaHaagerup.gauge`.
* `Published2.Links.AsaedaHaagerup.conn_connShape`: the shape of the proofs holds this connection.
-/

open Subfactor.AsaedaHaagerup Published2.Paragroup
open Published2.AsaedaHaagerup (cellValue beta fourGraphs connection)
open scoped ComplexConjugate

namespace Published2.Links.AsaedaHaagerup

/-! ### The four graphs -/

private theorem multigraph_ext {V : Type} {G G' : BipartiteMultigraph V} (h : G.adj = G'.adj)
    (h' : G.side = G'.side) : G = G' := by
  obtain ⟨⟩ := G
  obtain ⟨⟩ := G'
  obtain rfl := h
  obtain rfl := h'
  rfl

/-- The upper graphs agree. -/
theorem upper_eq : (CellBlock.fourGraphs conn).upper = fourGraphs.upper := by
  refine multigraph_ext (funext₂ fun a b => ?_) (funext fun a => ?_)
  · refine Eq.trans ?_ (PointedGraph.asaedaHaagerup_adj_eq_table a b).symm
    change (if adjTable a.1 b.1 = true then 1 else 0) = _
    revert a b
    decide +kernel
  · rw [Published2.AsaedaHaagerup.side_eq]
    change (!decide (startTable a.1 = true)) = _
    revert a
    decide

/-- There are as many vertical edges between any two vertices. -/
theorem card_edge_eq (v : Fin 15) (w : Fin 12) : Fintype.card (fourGraphs.Edge v w) =
    Fintype.card ((CellBlock.fourGraphs conn).Edge v w) := by
  refine (Published2.AsaedaHaagerup.card_edge v w).trans (Eq.trans ?_ (Fintype.card_congr
    (Equiv.refl {e : Fin 25 // sourceTable e = v ∧ targetTable e = w})))
  revert v w
  decide +kernel

/-- The official vertical edges between two vertices are the vertical edges of the proofs. As there
is at most one, the bijection is the only one. -/
noncomputable def edgeEquiv (v : Fin 15) (w : Fin 12) :
    fourGraphs.Edge v w ≃ (CellBlock.fourGraphs conn).Edge v w :=
  Fintype.equivOfCardEq (card_edge_eq v w)

/-- The lower graphs agree. -/
theorem lower_eq : (CellBlock.fourGraphs conn).lower = fourGraphs.lower := by
  refine multigraph_ext (funext₂ fun a b => ?_) (funext fun w => ?_)
  · refine Eq.trans ?_ (PointedGraph.asaedaHaagerupDual_adj_eq_table a b).symm
    change (if dualAdjTable a.1 b.1 = true then 1 else 0) = _
    revert a b
    decide +kernel
  · obtain ⟨e, rfl⟩ : ∃ e : Fin 25, targetTable e = w := by
      revert w
      decide
    have h := (CellBlock.fourGraphs conn).side_eq _ _ ⟨e, rfl, rfl⟩
    rw [upper_eq] at h
    exact h.symm.trans (fourGraphs.side_eq (sourceTable e) (targetTable e)
      ((edgeEquiv _ _).symm ⟨e, rfl, rfl⟩))

private theorem adj_of_upper {a b : Fin 15} (k : Fin (fourGraphs.upper.adj a b)) :
    adjTable a b = true := by
  rw [← upper_eq] at k
  by_contra h
  exact k.pos.ne' (if_neg h)

private theorem adj_of_lower {c d : Fin 12} (l : Fin (fourGraphs.lower.adj c d)) :
    dualAdjTable c d = true := by
  rw [← lower_eq] at l
  by_contra h
  exact l.pos.ne' (if_neg h)

private theorem mu_eq (v : Fin 15) : graph.μ v = 4 * fourGraphs.upperWeight v :=
  (weight_inl v).symm

private theorem dual_mu_eq (w : Fin 12) : dualGraph.μ w = 4 * fourGraphs.lowerWeight w := by
  refine Eq.trans ?_ (weight_inr w).symm
  change β * weight _ _ = _
  rw [weight]
  split_ifs <;> ring

/-! ### The gauge -/

/-- The sign of the vertical edge between two vertices. -/
def sign (v : Fin 15) (w : Fin 12) : ℤ :=
  if (v, w) = (2, 1) ∨ (v, w) = (3, 2) ∨ (v, w) = (4, 3) then -1 else 1

private theorem sign_sq (v : Fin 15) (w : Fin 12) : (sign v w : ℝ) ^ 2 = 1 := by
  unfold sign
  split_ifs <;> norm_num

/-- The gauge that changes the signs of three vertical edges. -/
noncomputable def gauge : fourGraphs.Gauge where
  upper _ _ := 1
  lower _ _ := 1
  vertical v w := if sign v w = 1 then 1 else -1
  upper_cast _ _ _ _ := by simp [Matrix.one_apply]
  lower_cast _ _ _ _ := by simp [Matrix.one_apply]

private theorem vertical_gauge_apply (v : Fin 15) (w : Fin 12) (m : fourGraphs.Edge v w) :
    (gauge.vertical v w).1 m m = sign v w := by
  have h : sign v w = 1 ∨ sign v w = -1 := by
    unfold sign
    split_ifs <;> simp
  obtain h | h := h <;> simp [gauge, h, Unitary.coe_neg]

/-- The gauge multiplies the value of a cell by the signs of its vertical edges. -/
theorem act_gauge (α : fourGraphs.Connection) ⦃a b : Fin 15⦄ ⦃c d : Fin 12⦄
    (k : Fin (fourGraphs.upper.adj a b)) (m : fourGraphs.Edge a c) (n : fourGraphs.Edge b d)
    (l : Fin (fourGraphs.lower.adj c d)) :
    gauge.act α k m n l = sign a c * sign b d * α k m n l := by
  have h := Published2.AsaedaHaagerup.isSimple_fourGraphs
  have := h.subsingleton_upper a b
  have := h.subsingleton_lower c d
  have := h.subsingleton_edge a c
  have := h.subsingleton_edge b d
  rw [FourGraphs.Gauge.act, Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ m,
    Fintype.sum_subsingleton _ n, Fintype.sum_subsingleton _ l, vertical_gauge_apply,
    vertical_gauge_apply]
  simp [gauge]
  ring

/-! ### The values -/

/-- The absolute values of the values of the connection on the cells whose upper left corner is an
even vertex. -/
noncomputable def modulus : Fin 9 → ℝ :=
  ![1, 1 / (beta ^ 2 - 1), beta * √(beta ^ 2 - 2) / (beta ^ 2 - 1), 1 / (2 * beta ^ 2 - 1),
    2 * beta * √(beta ^ 2 - 1) / (2 * beta ^ 2 - 1), 1 / (beta ^ 2 - 2),
    √(beta ^ 2 + 1) / (beta ^ 2 - 2), √(beta ^ 2 - 2) / √(2 * beta ^ 2 - 1),
    √(beta ^ 2 + 1) / √(2 * beta ^ 2 - 1)]

/-- The squares of these numbers, times `32`. -/
def square : Fin 9 → ℤ√17 :=
  ![32, ⟨52, -12⟩, ⟨-20, 12⟩, ⟨1056, -256⟩, ⟨-1024, 256⟩, ⟨9, -1⟩, ⟨23, 1⟩, ⟨208, -48⟩, ⟨-176, 48⟩]

private theorem modulus_nonneg (i : Fin 9) : 0 ≤ modulus i := by
  obtain ⟨h, h4, h0⟩ := Published2.AsaedaHaagerup.beta_facts
  have h1 : 0 ≤ beta ^ 2 - 1 := by linarith
  have h2 : 0 ≤ beta ^ 2 - 2 := by linarith
  have h3 : 0 ≤ 2 * beta ^ 2 - 1 := by linarith
  fin_cases i <;> simp [modulus] <;>
    first | positivity | linarith | (rw [abs_of_pos h0]; nlinarith)

private theorem modulus_sq (i : Fin 9) : 32 * modulus i ^ 2 = toReal (square i) := by
  obtain ⟨h, h4, h0⟩ := Published2.AsaedaHaagerup.beta_facts
  obtain ⟨hv, hr, ht, hg, -⟩ := Published2.AsaedaHaagerup.sqrt_facts
  obtain ⟨h0, h1, h2, h3, h5, -, -⟩ := Published2.AsaedaHaagerup.ne_facts
  have h17 : √17 = 2 * beta ^ 2 - 5 := sqrt_seventeen_eq
  fin_cases i <;> simp [modulus, square, toReal_apply, h17] <;> grind

/-- The cells whose upper left corner is an even vertex: the left edge, the right edge, the number
of the absolute value and the sign of the value in the proofs. -/
def evenCells : List (Fin 25 × Fin 25 × Fin 9 × ℤ) :=
  [(0, 14, 0, 1), (0, 15, 0, 1), (1, 14, 0, -1), (1, 15, 1, 1), (2, 15, 2, 1), (1, 16, 2, 1),
    (2, 16, 1, -1), (2, 17, 0, 1), (3, 16, 0, 1), (3, 17, 3, 1), (4, 17, 4, 1), (3, 18, 4, -1),
    (4, 18, 3, 1), (4, 20, 0, 1), (4, 19, 0, 1), (10, 18, 0, 1), (10, 20, 7, -1), (10, 19, 0, 1),
    (11, 20, 8, 1), (10, 21, 8, 1), (11, 21, 7, 1), (12, 21, 0, 1), (12, 24, 0, 1), (13, 24, 0, 1),
    (5, 18, 0, 1), (5, 20, 5, 1), (5, 19, 0, -1), (6, 20, 6, 1), (5, 22, 6, 1), (6, 22, 5, -1),
    (6, 23, 0, 1), (7, 22, 0, 1), (7, 23, 0, 1), (9, 23, 0, 1), (8, 22, 0, 1)]

private theorem exists_mem_evenCells : ∀ e e' : Fin 25, startTable (sourceTable e) = true →
    adjTable (sourceTable e) (sourceTable e') = true →
    dualAdjTable (targetTable e) (targetTable e') = true →
    ∃ q ∈ evenCells, q.1 = e ∧ q.2.1 = e' := by
  decide +kernel

private theorem cellTable_sq : ∀ q ∈ evenCells, q.2.2.2 ^ 2 = 1 ∧
    IsPos (q.2.2.2 * cellTable q.1 q.2.1) ∧
    cellTable q.1 q.2.1 ^ 2 * (scaleTable q.1 * scaleTable q.2.1 *
      (dualWeightTable (targetTable q.1) * weightTable (sourceTable q.2.1))) =
      2 ^ 21 * square q.2.2.1 := by
  decide +kernel

private theorem cellValue_eq : ∀ q ∈ evenCells,
    cellValue (sourceTable q.1) (sourceTable q.2.1) (targetTable q.1) (targetTable q.2.1) =
      sign (sourceTable q.1) (targetTable q.1) * sign (sourceTable q.2.1) (targetTable q.2.1) *
        (q.2.2.2 * modulus q.2.2.1) := by
  simp only [evenCells, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sourceTable, targetTable, cellValue, sign, modulus, neg_div]

/-- A number with a given sign and a given square. -/
private theorem mul_sqrt_eq {x P m : ℝ} {s : ℤ} (hs : s ^ 2 = 1) (hx : 0 < s * x) (hP : 0 < P)
    (hm : 0 ≤ m) (h : x ^ 2 * P = 2 ^ 21 * (32 * m ^ 2)) : x * √P / 8192 = s * m := by
  have hs1 : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have h1 : s * x * √P = 8192 * m := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hP.le, hs1, one_mul, h]
    ring
  linear_combination (s / 8192 : ℝ) * h1 - x * √P / 8192 * hs1

/-- The connection of the proofs on the cells whose upper left corner is an even vertex. -/
private theorem W_eq_of_side_eq_false {e e' : Fin 25}
    (h : fourGraphs.upper.side (sourceTable e) = false)
    (k : Fin (fourGraphs.upper.adj (sourceTable e) (sourceTable e')))
    (l : Fin (fourGraphs.lower.adj (targetTable e) (targetTable e'))) : conn.W e e' =
      ((sign (sourceTable e) (targetTable e) * sign (sourceTable e') (targetTable e') *
        cellValue (sourceTable e) (sourceTable e') (targetTable e) (targetTable e') : ℝ) : ℂ) := by
  rw [← upper_eq] at h
  obtain ⟨q, hq, rfl, rfl⟩ := exists_mem_evenCells e e' (by simpa [CellBlock.fourGraphs,
    CellBlock.bipartite] using h) (adj_of_upper k) (adj_of_lower l)
  obtain ⟨hs, hp, hsq⟩ := cellTable_sq q hq
  have hp := toReal_pos hp
  have hsq := congrArg toReal hsq
  rw [map_mul, map_pow, map_mul toReal (2 ^ 21), ← modulus_sq, map_pow, map_ofNat] at hsq
  rw [map_mul, map_intCast] at hp
  have key := mul_sqrt_eq hs hp (by
    rw [map_mul, map_mul, map_mul]
    exact mul_pos (mul_pos (data.Δ_pos q.1) (data.Δ_pos q.2.1))
      (mul_pos (data.νL_pos (targetTable q.1)) (data.νK_pos (sourceTable q.2.1))))
    (modulus_nonneg q.2.2.1) hsq
  refine congrArg Complex.ofReal (Eq.trans ?_ (key.trans ?_))
  · rw [← map_ofNat toReal 8192]
    rfl
  · rw [cellValue_eq q hq]
    linear_combination -(q.2.2.2 * modulus q.2.2.1) *
      (sign_sq (sourceTable q.1) (targetTable q.1) *
          (sign (sourceTable q.2.1) (targetTable q.2.1)) ^ 2 +
        sign_sq (sourceTable q.2.1) (targetTable q.2.1))

private theorem act_gauge_connection_of_edges {e e' : Fin 25}
    (k : Fin (fourGraphs.upper.adj (sourceTable e) (sourceTable e')))
    (m : fourGraphs.Edge (sourceTable e) (targetTable e))
    (n : fourGraphs.Edge (sourceTable e') (targetTable e'))
    (l : Fin (fourGraphs.lower.adj (targetTable e) (targetTable e'))) :
    gauge.act connection k m n l = conn.W e e' := by
  rw [act_gauge, connection, FourGraphs.Connection.renormalized]
  split_ifs with h
  · rw [W_eq_of_side_eq_false h k l]
    push_cast
    rfl
  · have h' : fourGraphs.upper.side (sourceTable e') = false := by
      have := fourGraphs.upper.side_ne _ _ k.pos.ne'
      cases h1 : fourGraphs.upper.side (sourceTable e') <;> simp_all
    have hr : fourGraphs.upperWeight (sourceTable e') * fourGraphs.lowerWeight (targetTable e) /
        (fourGraphs.upperWeight (sourceTable e) * fourGraphs.lowerWeight (targetTable e')) =
        graph.μ (sourceTable e') * dualGraph.μ (targetTable e) /
          (graph.μ (sourceTable e) * dualGraph.μ (targetTable e')) := by
      rw [mu_eq, mu_eq, dual_mu_eq, dual_mu_eq]
      ring
    refine Eq.trans ?_ (conn.flip e' e).symm
    rw [W_eq_of_side_eq_false h' (k.cast (fourGraphs.upper.adj_comm _ _))
      (l.cast (fourGraphs.lower.adj_comm _ _))]
    change (sign _ _ : ℂ) * sign _ _ * ((√_ : ℝ) * conj ((cellValue _ _ _ _ : ℝ) : ℂ)) =
      (√(graph.μ (sourceTable e') * dualGraph.μ (targetTable e) /
        (graph.μ (sourceTable e) * dualGraph.μ (targetTable e'))) : ℝ) * _
    rw [← hr, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring

/-- **The connection of the proofs is the official one**, up to the gauge that changes the signs of
three vertical edges. -/
theorem act_gauge_connection ⦃a b : Fin 15⦄ ⦃c d : Fin 12⦄ (k : Fin (fourGraphs.upper.adj a b))
    (m : fourGraphs.Edge a c) (n : fourGraphs.Edge b d) (l : Fin (fourGraphs.lower.adj c d)) :
    gauge.act connection k m n l = conn.W (edgeEquiv a c m).1 (edgeEquiv b d n).1 := by
  obtain ⟨e, rfl, rfl⟩ := edgeEquiv a c m
  obtain ⟨e', rfl, rfl⟩ := edgeEquiv b d n
  exact act_gauge_connection_of_edges k m n l

/-- The shape `Subfactor.AsaedaHaagerup.connShape` of the proofs is that of this connection. -/
theorem conn_connShape : connShape.conn = conn :=
  rfl

end Published2.Links.AsaedaHaagerup
