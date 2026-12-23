/-
Values of the Perron–Frobenius vector of a pointed graph.
-/
import Canon.Lemmas.Graph.DynkinEigenvector
import Canon.Published2.PrincipalGraph.PerronVector

/-!
# Values of the Perron–Frobenius vector

The vector is found by exhibiting a positive eigenvector with the entry `1` at the base vertex
(`Published2.PointedGraph.perronVector_eq`).  For the path with `n` vertices its entries are the
quantum integers at `exp (iπ / (n + 1))`, written as quotients of sines
(`Published2.PointedGraph.perronVector_dynkinTypeA`), and for the diagram `E₆` they lie in
`ℚ(√2, √3)` (`Published2.PointedGraph.perronVector_dynkinTypeE_six`).
-/

open Real

namespace Published2.PointedGraph

variable {V : Type*} [Fintype V] {G : PointedGraph V}

/-- The entries of the Perron–Frobenius vector are positive. -/
theorem perronVector_pos (hG : G.IsConnected) (v : V) : 0 < perronVector G hG v :=
  (PointedGraph.existsUnique_pos_eigenvector hG).choose_spec.1.1 v

/-- The entry at the base vertex is `1`. -/
theorem perronVector_base (hG : G.IsConnected) : perronVector G hG G.base = 1 :=
  (PointedGraph.existsUnique_pos_eigenvector hG).choose_spec.1.2.1

/-- The Perron–Frobenius vector is an eigenvector. -/
theorem exists_sum_adj_mul_perronVector (hG : G.IsConnected) :
    ∃ δ : ℝ, ∀ v, ∑ w, (G.adj v w : ℝ) * perronVector G hG w = δ * perronVector G hG v :=
  (PointedGraph.existsUnique_pos_eigenvector hG).choose_spec.1.2.2

/-- A positive eigenvector with the entry `1` at the base vertex is the Perron–Frobenius vector. -/
theorem perronVector_eq (hG : G.IsConnected) {d : V → ℝ} {δ : ℝ} (hd : ∀ v, 0 < d v)
    (h1 : d G.base = 1) (h : ∀ v, ∑ w, (G.adj v w : ℝ) * d w = δ * d v) :
    perronVector G hG = d :=
  (PointedGraph.existsUnique_pos_eigenvector hG).unique
    (PointedGraph.existsUnique_pos_eigenvector hG).choose_spec.1 ⟨hd, h1, δ, h⟩

/-- The path with `n` vertices is connected. -/
theorem isConnected_dynkinTypeA (n : ℕ) : (PointedGraph.dynkinTypeA n).IsConnected := by
  obtain ⟨f, -, hf⟩ := Subfactor.dynkinTypeA_isomorphic_threeArm n
  exact PointedGraph.UnderlyingIsomorphic.isConnected ⟨f, hf⟩
    (PointedGraph.isConnected_threeArmTree _ _ _)

/-- The entries of the adjacency matrix of the path with `n` vertices. -/
theorem dynkinTypeA_adj (n : ℕ) (v w : Fin (n - 1 + 1)) :
    (PointedGraph.dynkinTypeA n).adj v w =
      if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0 := by
  refine (SimpleGraph.adjMatrix_apply _ _ _).trans (if_congr ?_ rfl rfl)
  simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

/-- Sums over the neighbours of a vertex of a path, for a function that vanishes just outside. -/
theorem sum_dynkinTypeA_adj_mul {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0)
    (h1 : f (n + 1) = 0) (v : Fin (n - 1 + 1)) :
    ∑ w, ((PointedGraph.dynkinTypeA n).adj v w : ℝ) * f (w.val + 1) =
      f v.val + f (v.val + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [dynkinTypeA_adj]
  have key : ∀ j ∈ Finset.range (m + 1),
      ((if v.val + 1 = j ∨ j + 1 = v.val then 1 else 0 : ℕ) : ℝ) * f (j + 1) = (if v.val + 1 = j then f (v.val + 2) else 0) +
        if j + 1 = v.val then f v.val else 0 := by
    intro j _
    by_cases ha : v.val + 1 = j
    · subst ha
      have : ¬ v.val + 1 + 1 = v.val := by omega
      simp [this]
    · by_cases hb : j + 1 = v.val
      · rw [← hb]
        have : ¬ j + 1 + 1 = j := by omega
        simp [this]
      · simp [ha, hb]
  have e := Fin.sum_univ_eq_sum_range
    (fun j => ((if v.val + 1 = j ∨ j + 1 = v.val then 1 else 0 : ℕ) : ℝ) * f (j + 1)) (m + 1)
  refine e.trans ?_
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  have hv := v.isLt
  simp only [Nat.add_sub_cancel] at hv
  have ha : (∑ j ∈ Finset.range (m + 1), if v.val + 1 = j then f (v.val + 2) else 0) =
      f (v.val + 2) := by
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h
      rw [show v.val + 2 = m + 1 + 1 by omega, h1]
  have hb : (∑ j ∈ Finset.range (m + 1), if j + 1 = v.val then f v.val else 0) = f v.val := by
    obtain hv0 | ⟨j, hj⟩ : v.val = 0 ∨ ∃ j, v.val = j + 1 :=
      (Nat.eq_zero_or_eq_succ_pred v.val).imp id fun h => ⟨_, h⟩
    · simp [hv0, h0]
    · rw [hj]
      simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq' , if_pos (Finset.mem_range.2 (by omega))]
  rw [ha, hb, add_comm]

/-- **The path with `n` vertices**: the entries of the Perron–Frobenius vector are the quantum
integers `[1], [2], …, [n]` at `exp (iπ / (n + 1))`. -/
theorem perronVector_dynkinTypeA {n : ℕ} (hn : 1 ≤ n) (v : Fin (n - 1 + 1)) :
    perronVector (PointedGraph.dynkinTypeA n) (isConnected_dynkinTypeA n) v =
      sin ((v.val + 1) * (π / (n + 1))) / sin (π / (n + 1)) := by
  have hn' : (0 : ℝ) < n + 1 := by positivity
  have hpos : ∀ j : ℕ, 1 ≤ j → j < n + 1 → 0 < sin (j * (π / (n + 1))) := fun j h1 h2 => by
    have h1' : (0 : ℝ) < j := by exact_mod_cast h1
    have h2' : (j : ℝ) < n + 1 := by exact_mod_cast h2
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← mul_div_assoc, div_lt_iff₀ hn', mul_comm π]
    exact mul_lt_mul_of_pos_right h2' pi_pos
  have hs : 0 < sin (π / (n + 1)) := by simpa using hpos 1 le_rfl (by omega)
  let f : ℕ → ℝ := fun j => sin (j * (π / (n + 1))) / sin (π / (n + 1))
  have hf : ∀ w : Fin (n - 1 + 1), f (w.val + 1) =
      sin ((w.val + 1) * (π / (n + 1))) / sin (π / (n + 1)) := fun w => by simp [f]
  refine (congrFun (perronVector_eq (δ := 2 * cos (π / (n + 1))) (isConnected_dynkinTypeA n)
    (d := fun w => f (w.val + 1)) (fun w => ?_) ?_ fun w => ?_) v).trans (hf v)
  · exact div_pos (hpos _ (by omega) (by have := w.isLt; omega)) hs
  · change f (0 + 1) = 1
    simp only [f, zero_add, Nat.cast_one, one_mul]
    exact div_self hs.ne'
  · rw [sum_dynkinTypeA_adj_mul hn f (by simp [f]) ?_ w]
    · have key : ∀ θ : ℝ, sin (w.val * θ) + sin ((w.val + 2) * θ) =
          2 * cos θ * sin ((w.val + 1) * θ) := fun θ => by
        rw [show (w.val : ℝ) * θ = (w.val + 1) * θ - θ by ring,
          show ((w.val : ℝ) + 2) * θ = (w.val + 1) * θ + θ by ring, sin_sub, sin_add]
        ring
      simp only [f, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ← add_div, key]
      exact mul_div_assoc _ _ _
    · have : ((n + 1 : ℕ) : ℝ) * (π / (n + 1)) = π := by
        push_cast
        field_simp
      simp only [f, this, sin_pi, zero_div]

/-- The diagram `E₆` is connected. -/
theorem isConnected_dynkinTypeE_six : (PointedGraph.dynkinTypeE 6).IsConnected :=
  PointedGraph.isConnected_threeArmTree _ _ _

/-- **The diagram `E₆`**, pointed at the end of a long arm: with `δ = (√6 + √2) / 2` the entries of
the Perron–Frobenius vector are `1, δ, 1 + √3, δ, 1` along the path, and `√2` at the last vertex. -/
theorem perronVector_dynkinTypeE_six :
    perronVector (PointedGraph.dynkinTypeE 6) isConnected_dynkinTypeE_six =
      ![1, (√6 + √2) / 2, 1 + √3, (√6 + √2) / 2, 1, √2] := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← sqrt_mul (by norm_num)]; norm_num
  refine perronVector_eq (δ := (√6 + √2) / 2) _ (fun v => ?_) rfl fun v => ?_
  · fin_cases v <;> simp <;> positivity
  · have hadj : ∀ a b : Fin 6, (PointedGraph.dynkinTypeE 6).adj a b =
        if (a.val, b.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (2, 5),
          (5, 2)] then 1 else 0 := by decide
    rw [h6]
    fin_cases v <;> simp [Fin.sum_univ_succ, hadj] <;>
      first
      | linear_combination (-√2 / 2) * h3
      | linear_combination (-(√3 + 1) / 2) * h2
      | linear_combination (-(√3 + 1) ^ 2 / 4) * h2 - (1 / 2) * h3

end Published2.PointedGraph
