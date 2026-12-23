/-
The connection of spin one on the path with six vertices is the official connection.
-/
import Canon.Lemmas.Links2.Paragroup.SpinConnection
import Canon.Lemmas.Links2.Proofs.SmallIndex.SpinOneGraph
import Canon.Lemmas.Links2.Proofs.Subfactor.CellBlock
import Canon.Lemmas.Links2.Proofs.Subfactor.SquareGauge

/-!
# The connection of spin one

The proofs give the connection of spin one on the path with six vertices by tables over `ℤ[c]` with
`c = 2 cos (π / 7)`.  It lies on the official four graphs of the object `V₂` on the diagram `A₆`,
and up to a gauge, the signs of five vertical edges, it is the official connection, whose values are
quantum `6j`-symbols.

## Main results

* `Published2.Links.SpinOne.upper_eq`, `Published2.Links.SpinOne.lower_eq`,
  `Published2.Links.SpinOne.edgeEquiv`: the four graphs agree.
* `Published2.Links.SpinOne.act_gauge_spinConnection`: the connections agree up to the gauge.
-/

open SmallIndexSubfactors.SpinOne Published2.Paragroup QuantumGroup.SixJHalf
open scoped ComplexConjugate

namespace Published2.Links.SpinOne

/-- The weights of the proofs are the quantum integers. -/
theorem sineInt_seven (i : Fin 6) : sineInt 7 (i + 1) = value (weightTable i) := by
  rw [← perronVector_dynkinTypeA_six]
  refine (congrFun (PointedGraph.perronVector_eq (PointedGraph.isConnected_dynkinTypeA 6)
    (d := fun i : Fin 6 => sineInt 7 (i + 1)) (δ := sineInt 7 2)
    (fun i => sineInt_pos i.val.succ_pos (by omega)) (sineInt_one (by norm_num))
      fun v => ?_) i).symm
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_)
    (SpinConnection.sum_adj_sineInt (n := 6) (by norm_num) v)
  rw [show (PointedGraph.dynkinTypeA 6).adj v w = (dynkinPath 6).adj v w by revert v w; decide]

/-! ### The cells of the official connection -/

/-- The spin and the corners of a cell, from three natural numbers; the four cases are the
directions in which the labels grow. -/
def corners (i : Fin 4) (p q r : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match i with
  | 0 => (p + q, p + r, p + r + 1, q + r, q + r + 1)
  | 1 => (p + q + 1, p + r, p + r + 1, q + r + 1, q + r)
  | 2 => (p + q, p + r + 1, p + r, q + r + 1, q + r)
  | 3 => (p + q + 1, p + r + 1, p + r, q + r, q + r + 1)

/-- The two quantum integers in the value of a cell. -/
def factors (i : Fin 4) (p q r : ℕ) : ℕ × ℕ :=
  match i with
  | 0 | 2 => (r, p + q + r + 1)
  | 1 | 3 => (p, q)

/-- The value of a cell. -/
theorem cell_corners {N : ℕ} (i : Fin 4) {p q r k a b c d : ℕ} (h : p + q + r + 2 < N)
    (hc : corners i p q r = (k, a, b, c, d)) : cell N k a b c d = (-1) ^ (p + q + r + 1) *
      √(sineInt N ((factors i p q r).1 + 1) * sineInt N ((factors i p q r).2 + 1) /
        (sineInt N (a + 1) * sineInt N (d + 1))) := by
  fin_cases i <;> simp only [corners, Prod.mk.injEq] at hc <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
  exacts [cell_up_up h, cell_up_down h, cell_down_down h, cell_down_up h]

/-! ### The gauge -/

/-- The sign of the vertical edge between two vertices. -/
def sign (v w : Fin 6) : ℤ :=
  if v = 3 ∨ v = 2 ∧ w ≠ 0 then -1 else 1

/-- The cells of the proofs: their corners, signs and squares. -/
theorem exists_corners : ∀ e e' : Fin 12, adjTable (upper e) (upper e') = true →
    adjTable (lower e) (lower e') = true → ∃ (i p q r : Fin 4),
      p.val + q.val + r.val + 2 < 7 ∧
      corners i p q r = (2, (upper e).val, (upper e').val, (lower e).val, (lower e').val) ∧
      ∃ (hx : (factors i p q r).1 < 6) (hy : (factors i p q r).2 < 6),
        IsPos ((-1) ^ (p.val + q.val + r.val + 1) *
          (sign (upper e) (lower e) * sign (upper e') (lower e')) * cellTable e e') ∧
        cellTable e e' ^ 2 * (scaleTable e * scaleTable e' *
          (weightTable (lower e) * weightTable (upper e'))) *
            (weightTable (upper e) * weightTable (lower e')) =
          weightTable ⟨_, hx⟩ * weightTable ⟨_, hy⟩ := by
  decide +kernel

/-- A number with a given sign and a given square. -/
theorem mul_sqrt_eq {x P D n ε : ℝ} (hε : ε ^ 2 = 1) (hx : 0 < ε * x) (hD : 0 < D)
    (h : x ^ 2 * P * D = n) : x * √P = ε * √(n / D) := by
  have h1 : ε * x * √P = √(n / D) := by
    rw [← h, mul_div_cancel_right₀ _ hD.ne', Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs,
      ← one_mul |x|, ← Real.sqrt_one, ← hε, Real.sqrt_sq_eq_abs, ← abs_mul, abs_of_pos hx]
  rw [← h1]
  linear_combination -(x * √P) * hε

/-- The values of the connection of the proofs. -/
theorem connection_W {e e' : Fin 12} (h : adjTable (upper e) (upper e') = true)
    (h' : adjTable (lower e) (lower e') = true) : connection.W e e' =
      ((sign (upper e) (lower e) * sign (upper e') (lower e') *
        cell 7 2 (upper e) (upper e') (lower e) (lower e') : ℝ) : ℂ) := by
  obtain ⟨i, p, q, r, hN, hc, hx, hy, hpos, hsq⟩ := exists_corners e e' h h'
  have hs : ∀ v w, (sign v w : ℝ) ^ 2 = 1 := fun v w => by unfold sign; split_ifs <;> norm_num
  have hpos := value_pos hpos
  have hsq := congrArg value hsq
  simp only [map_mul, map_pow, map_neg, map_one, map_intCast] at hpos hsq
  have hw : ∀ v, 0 < value (weightTable v) := data.νK_pos
  have key := mul_sqrt_eq (x := value (cellTable e e')) (n := value (weightTable ⟨_, hx⟩) *
      value (weightTable ⟨_, hy⟩)) (by
    rw [mul_pow, mul_pow, hs, hs, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num) hpos (mul_pos (hw (upper e)) (hw (lower e'))) hsq
  have hx' : sineInt 7 ((factors i p q r).1 + 1) = value (weightTable ⟨_, hx⟩) :=
    sineInt_seven ⟨_, hx⟩
  have hy' : sineInt 7 ((factors i p q r).2 + 1) = value (weightTable ⟨_, hy⟩) :=
    sineInt_seven ⟨_, hy⟩
  have hcell := cell_corners i hN hc
  rw [hx', hy', sineInt_seven, sineInt_seven] at hcell
  refine congrArg Complex.ofReal (Eq.trans ?_ (key.trans (by rw [hcell]; ring)))
  change value (cellTable e e') * √(value (scaleTable e * scaleTable e' *
    (weightTable (lower e) * weightTable (upper e')))) / value 1 = _
  rw [map_one, div_one]
  simp only [map_mul]

/-! ### The four graphs -/

private theorem multigraph_ext {V : Type} {G G' : BipartiteMultigraph V} (h : G.adj = G'.adj)
    (h' : G.side = G'.side) : G = G' := by
  obtain ⟨⟩ := G
  obtain ⟨⟩ := G'
  obtain rfl := h
  obtain rfl := h'
  rfl

/-- The upper graphs agree. -/
theorem upper_eq : (CellBlock.fourGraphs connection).upper = (spinSquare 6 2).upper := by
  refine multigraph_ext (funext₂ fun a b => ?_) (funext fun a => ?_)
  · change (if adjTable a b = true then 1 else 0) =
      if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0
    revert a b
    decide
  · change (!decide (evenTable a = true)) = (decide (Odd (2 : Fin 6).val) ^^ decide (Odd a.val))
    revert a
    decide

/-- The lower graphs agree. -/
theorem lower_eq : (CellBlock.fourGraphs connection).lower = (spinSquare 6 2).lower := by
  refine multigraph_ext (funext₂ fun a b => ?_) (funext fun a => ?_)
  · change (if adjTable a b = true then 1 else 0) =
      if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0
    revert a b
    decide
  · change (!decide (evenTable a = true)) = decide (Odd a.val)
    revert a
    decide

/-- There are as many vertical edges between any two vertices. -/
theorem card_edge_eq (v w : Fin 6) : Fintype.card ((spinSquare 6 2).Edge v w) =
    Fintype.card ((CellBlock.fourGraphs connection).Edge v w) := by
  refine (SpinConnection.card_edge 2 v w).trans (Eq.trans ?_ (Fintype.card_congr
    (Equiv.refl {e : Fin 12 // upper e = v ∧ lower e = w})))
  revert v w
  decide

/-- The official vertical edges between two vertices are the vertical edges of the proofs.  As there
is at most one, the bijection is the only one. -/
noncomputable def edgeEquiv (v w : Fin 6) :
    (spinSquare 6 2).Edge v w ≃ (CellBlock.fourGraphs connection).Edge v w :=
  Fintype.equivOfCardEq (card_edge_eq v w)

/-! ### The gauge -/

/-- The gauge that changes the signs of five vertical edges. -/
noncomputable def gauge : (spinSquare 6 2).Gauge where
  upper _ _ := 1
  lower _ _ := 1
  vertical v w := if sign v w = 1 then 1 else -1
  upper_cast _ _ _ _ := by simp [Matrix.one_apply]
  lower_cast _ _ _ _ := by simp [Matrix.one_apply]

private theorem vertical_gauge_apply (v w : Fin 6) (m : (spinSquare 6 2).Edge v w) :
    (gauge.vertical v w).1 m m = sign v w := by
  have h : sign v w = 1 ∨ sign v w = -1 := by
    unfold sign
    split_ifs <;> simp
  obtain h | h := h <;> simp [gauge, h, Unitary.coe_neg]

/-- **The connection of spin one is the official connection of the object `V₂` on the diagram
`A₆`**, up to the gauge that changes the signs of five vertical edges. -/
theorem act_gauge_spinConnection ⦃a b c d : Fin 6⦄ (k : Fin ((spinSquare 6 2).upper.adj a b))
    (m : (spinSquare 6 2).Edge a c) (n : (spinSquare 6 2).Edge b d)
    (l : Fin ((spinSquare 6 2).lower.adj c d)) :
    gauge.act (spinConnection 6 2) k m n l =
      connection.W (edgeEquiv a c m).1 (edgeEquiv b d n).1 := by
  have h : adjTable a b = true := by
    rw [← upper_eq] at k
    exact of_not_not fun h => k.pos.ne' (if_neg h)
  have h' : adjTable c d = true := by
    rw [← lower_eq] at l
    exact of_not_not fun h => l.pos.ne' (if_neg h)
  rw [SquareGauge.act_apply (SpinConnection.isSimple 6 2), vertical_gauge_apply,
    vertical_gauge_apply, SpinConnection.spinConnection_eq]
  obtain ⟨e, rfl, rfl⟩ := edgeEquiv a c m
  obtain ⟨e', rfl, rfl⟩ := edgeEquiv b d n
  refine Eq.trans ?_ (connection_W h h').symm
  push_cast
  simp only [gauge, OneMemClass.coe_one, Matrix.one_apply_eq, map_one, mul_one, map_intCast]
  exact mul_right_comm _ _ _

end Published2.Links.SpinOne
