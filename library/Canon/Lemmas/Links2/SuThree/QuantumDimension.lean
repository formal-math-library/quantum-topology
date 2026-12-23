/-
The Perron–Frobenius vector of the principal graph of `su(3)` at level `k`.
-/
import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.Published2.SuThree.PrincipalGraph

/-!
# Quantum dimensions for `su(3)`

The Perron–Frobenius vector of the principal graph of `su(3)` at level `k` has the entry
`[a + 1] [b + 1] [a + b + 2] / [2]` at the label `(a, b)`, where `[n]` is the quantum integer at
`exp (iπ / (k + 3))`, and its eigenvalue is `[3]`
(`Published2.SuThree.perronVector_principalGraph`, `Published2.SuThree.sum_adj_mul_sineProduct`).
-/

open Real

namespace Published2.SuThree

variable {k : ℕ}

/-- The entries of the adjacency matrix, with the steps written with integers. -/
theorem principalGraph_adj (l m : Vertex k) :
    ((principalGraph k).adj l m : ℝ) =
      let s : ℤ := if (l.1.1.val + 2 * l.1.2.val) % 3 = 0 then 1 else -1
      (if (m.1.1.val : ℤ) = l.1.1.val + s ∧ (m.1.2.val : ℤ) = l.1.2.val then 1 else 0) +
      (if (m.1.1.val : ℤ) = l.1.1.val - s ∧ (m.1.2.val : ℤ) = l.1.2.val + s then 1 else 0) +
      if (m.1.1.val : ℤ) = l.1.1.val ∧ (m.1.2.val : ℤ) = l.1.2.val - s then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hl, hl'⟩ := l
  obtain ⟨⟨c, d⟩, hm, hm'⟩ := m
  have e : (principalGraph k).adj ⟨(a, b), hl, hl'⟩ ⟨(c, d), hm, hm'⟩ =
      if (c.val = a.val + 1 ∧ d.val = b.val) ∨ (c.val + 1 = a.val ∧ d.val = b.val + 1) ∨
        (c.val = a.val ∧ d.val + 1 = b.val) ∨ (a.val = c.val + 1 ∧ b.val = d.val) ∨
        (a.val + 1 = c.val ∧ b.val = d.val + 1) ∨ (a.val = c.val ∧ b.val + 1 = d.val)
      then 1 else 0 := by
    refine (SimpleGraph.adjMatrix_apply _ _ _).trans (if_congr ?_ rfl rfl)
    simp only [SimpleGraph.fromRel_adj, ne_eq, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
    omega
  rw [e]
  simp only at hl hl' hm hm' ⊢
  by_cases h0 : (a.val + 2 * b.val) % 3 = 0
  · simp only [h0, if_true]
    by_cases h1 : (c.val : ℤ) = a.val + 1 ∧ (d.val : ℤ) = b.val
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), if_neg (by omega)]; norm_num
    · by_cases h2 : (c.val : ℤ) = a.val - 1 ∧ (d.val : ℤ) = b.val + 1
      · rw [if_pos (by omega), if_neg h1, if_pos h2, if_neg (by omega)]; norm_num
      · by_cases h3 : (c.val : ℤ) = a.val ∧ (d.val : ℤ) = b.val - 1
        · rw [if_pos (by omega), if_neg h1, if_neg h2, if_pos h3]; norm_num
        · rw [if_neg (by omega), if_neg h1, if_neg h2, if_neg h3]; norm_num
  · simp only [h0, if_false]
    by_cases h1 : (c.val : ℤ) = a.val + -1 ∧ (d.val : ℤ) = b.val
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), if_neg (by omega)]; norm_num
    · by_cases h2 : (c.val : ℤ) = a.val - -1 ∧ (d.val : ℤ) = b.val + -1
      · rw [if_pos (by omega), if_neg h1, if_pos h2, if_neg (by omega)]; norm_num
      · by_cases h3 : (c.val : ℤ) = a.val ∧ (d.val : ℤ) = b.val - -1
        · rw [if_pos (by omega), if_neg h1, if_neg h2, if_pos h3]; norm_num
        · rw [if_neg (by omega), if_neg h1, if_neg h2, if_neg h3]; norm_num

/-- The sum over the vertices that picks out one label, for a function that vanishes where there is
no vertex. -/
theorem sum_vertex_ite (D : ℤ → ℤ → ℝ) {x y : ℤ} (ht : (x + 2 * y) % 3 = 0 ∨ (x + 2 * y) % 3 = 1)
    (h0 : ¬ (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ k) → D x y = 0) :
    ∑ m : Vertex k, (if (m.1.1.val : ℤ) = x ∧ (m.1.2.val : ℤ) = y then 1 else 0) *
      D m.1.1.val m.1.2.val = D x y := by
  by_cases h : 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ k
  · obtain ⟨hx, hy, hk⟩ := h
    lift x to ℕ using hx
    lift y to ℕ using hy
    let m₀ : Vertex k := ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), by simp only; omega⟩
    rw [Finset.sum_eq_single m₀]
    · simp [m₀]
    · rintro ⟨⟨c, d⟩, hm⟩ - hne
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      refine hne (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · exact_mod_cast h1
      · exact_mod_cast h2
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [h0 h]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact h ⟨by omega, by omega, by exact_mod_cast m.2.1⟩

/-- The identity behind the fusion rule of the representation of dimension three. -/
theorem sin_mul_sin_mul_sin_add (X Y t : ℝ) :
    sin (X + t) * sin Y * sin (X + Y + t) + sin (X - t) * sin (Y + t) * sin (X + Y) +
      sin X * sin (Y - t) * sin (X + Y - t) =
      (1 + 2 * cos (2 * t)) * (sin X * sin Y * sin (X + Y)) := by
  have key : ∀ A B : ℝ, 4 * (sin A * sin B * sin (A + B)) =
      sin (2 * A) + sin (2 * B) - sin (2 * A + 2 * B) := fun A B => by
    have hA := sin_sq_add_cos_sq A
    have hB := sin_sq_add_cos_sq B
    rw [sin_add (2 * A), sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul, sin_add]
    linear_combination (4 * sin B * cos B) * hA + (4 * sin A * cos A) * hB
  have h1 := key (X + t) Y
  have h2 := key (X - t) (Y + t)
  have h3 := key X (Y - t)
  have h4 := key X Y
  rw [show X + t + Y = X + Y + t by ring] at h1
  rw [show X - t + (Y + t) = X + Y by ring] at h2
  rw [show X + (Y - t) = X + Y - t by ring] at h3
  have e1 : sin (2 * (X + t)) + sin (2 * (X - t)) = 2 * cos (2 * t) * sin (2 * X) := by
    rw [mul_add, mul_sub, sin_add, sin_sub]; ring
  have e2 : sin (2 * (Y + t)) + sin (2 * (Y - t)) = 2 * cos (2 * t) * sin (2 * Y) := by
    rw [mul_add, mul_sub, sin_add, sin_sub]; ring
  have e3 : sin (2 * (X + t) + 2 * Y) + sin (2 * X + 2 * (Y - t)) =
      2 * cos (2 * t) * sin (2 * X + 2 * Y) := by
    rw [show 2 * (X + t) + 2 * Y = 2 * X + 2 * Y + 2 * t by ring,
      show 2 * X + 2 * (Y - t) = 2 * X + 2 * Y - 2 * t by ring, sin_add (2 * X + 2 * Y),
      sin_sub (2 * X + 2 * Y)]
    ring
  rw [show 2 * (X - t) + 2 * (Y + t) = 2 * X + 2 * Y by ring] at h2
  linear_combination (h1 + h2 + h3 - (1 + 2 * cos (2 * t)) * h4 + e1 + e2 - e3) / 4

/-- The product of sines whose quotient by its value at `(0, 0)` is the quantum dimension of the
label `(x, y)`. -/
noncomputable def sineProduct (k : ℕ) (x y : ℤ) : ℝ :=
  sin ((x + 1) * (π / (k + 3))) * sin ((y + 1) * (π / (k + 3))) *
    sin ((x + 1) * (π / (k + 3)) + (y + 1) * (π / (k + 3)))

/-- The product of sines is positive at the labels of level `k`. -/
theorem sineProduct_pos {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : x + y ≤ k) :
    0 < sineProduct k x y := by
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  have hk' : (x : ℝ) + y ≤ k := by exact_mod_cast hk
  have h3 : (0 : ℝ) < k + 3 := by positivity
  have key : ∀ z : ℝ, 0 < z → z < k + 3 → 0 < sin (z * (π / (k + 3))) := fun z h1 h2 => by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← mul_div_assoc, div_lt_iff₀ h3, mul_comm π]
    exact mul_lt_mul_of_pos_right h2 pi_pos
  refine mul_pos
    (mul_pos (key _ (by linarith) (by linarith)) (key _ (by linarith) (by linarith))) ?_
  rw [← add_mul]
  exact key _ (by linarith) (by linarith)

/-- The product of sines vanishes on the three lines around the labels of level `k`. -/
theorem sineProduct_eq_zero {x y : ℤ} (h : x = -1 ∨ y = -1 ∨ x + y = k + 1) :
    sineProduct k x y = 0 := by
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rcases h with rfl | rfl | h
  · simp [sineProduct]
  · simp [sineProduct]
  · have h' : (x : ℝ) + y = k + 1 := by exact_mod_cast h
    have : ((x : ℝ) + 1) * (π / (k + 3)) + (y + 1) * (π / (k + 3)) = π := by
      rw [← add_mul, show (x : ℝ) + 1 + (y + 1) = k + 3 by linarith, mul_div_cancel₀ _ h3]
    rw [sineProduct, this, sin_pi, mul_zero]

/-- The products of sines form an eigenvector of the adjacency matrix. -/
theorem sum_adj_mul_sineProduct (l : Vertex k) :
    ∑ m, ((principalGraph k).adj l m : ℝ) * sineProduct k m.1.1.val m.1.2.val =
      (1 + 2 * cos (2 * (π / (k + 3)))) * sineProduct k l.1.1.val l.1.2.val := by
  obtain ⟨⟨a, b⟩, hl, hl'⟩ := l
  simp only at hl hl'
  simp only [principalGraph_adj]
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, (s = 1 ∧ (a.val + 2 * b.val) % 3 = 0 ∨
      s = -1 ∧ (a.val + 2 * b.val) % 3 = 1) ∧
      (if (a.val + 2 * b.val) % 3 = 0 then (1 : ℤ) else -1) = s := by
    by_cases h : (a.val + 2 * b.val) % 3 = 0
    · exact ⟨1, .inl ⟨rfl, h⟩, if_pos h⟩
    · exact ⟨-1, .inr ⟨rfl, by omega⟩, if_neg h⟩
  rw [hs']
  simp only [add_mul, Finset.sum_add_distrib]
  rw [sum_vertex_ite (sineProduct k) (by omega) fun h => sineProduct_eq_zero (by omega),
    sum_vertex_ite (sineProduct k) (by omega) fun h => sineProduct_eq_zero (by omega),
    sum_vertex_ite (sineProduct k) (by omega) fun h => sineProduct_eq_zero (by omega)]
  have e := sin_mul_sin_mul_sin_add ((a.val + 1) * (π / (k + 3))) ((b.val + 1) * (π / (k + 3)))
    (s * (π / (k + 3)))
  have hc : cos (2 * (s * (π / (k + 3)))) = cos (2 * (π / (k + 3))) := by
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp
    · rw [show (2 : ℝ) * (((-1 : ℤ) : ℝ) * (π / (k + 3))) = -(2 * (π / (k + 3))) by push_cast; ring,
        cos_neg]
  rw [hc] at e
  simp only [sineProduct]
  push_cast
  convert e using 3 <;> ring_nf

/-- A pointed graph is connected when every vertex but the base vertex has a neighbour of smaller
rank. -/
theorem isConnected_of_rank {V : Type*} (G : PointedGraph V) (f : V → ℕ)
    (h : ∀ v, v ≠ G.base → ∃ w, G.adj v w ≠ 0 ∧ f w < f v) : G.IsConnected := by
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨G.base, ?_⟩
  suffices key : ∀ n v, f v = n →
      (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Reachable G.base v from fun v => key _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro v rfl
    by_cases hv : v = G.base
    · rw [hv]
    · obtain ⟨w, hvw, hw⟩ := h v hv
      refine (ih _ hw w rfl).trans (SimpleGraph.Adj.reachable ?_)
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hw.ne (by rw [e]), .inr hvw⟩

/-- The principal graph of `su(3)` at level `k` is connected. -/
theorem isConnected_principalGraph (k : ℕ) : (principalGraph k).IsConnected := by
  let f : Vertex k → ℕ := fun l => 2 * (l.1.1.val + l.1.2.val) +
    if (l.1.1.val + 2 * l.1.2.val) % 3 = 0 ∧ l.1.2.val = 0 ∨
      (l.1.1.val + 2 * l.1.2.val) % 3 = 1 ∧ l.1.1.val = 0 then 1 else 0
  refine isConnected_of_rank _ f ?_
  rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hl, hl'⟩ hne
  simp only at hl hl'
  have hne' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hne rfl
  obtain ⟨c, d, hm, hm', hadj, hf⟩ : ∃ c d : ℕ, c + d ≤ k ∧ (c + 2 * d) % 3 ≤ 1 ∧
      ((c = a + 1 ∧ d = b) ∨ (c + 1 = a ∧ d = b + 1) ∨ (c = a ∧ d + 1 = b) ∨
        (a = c + 1 ∧ b = d) ∨ (a + 1 = c ∧ b = d + 1) ∨ (a = c ∧ b + 1 = d)) ∧
      (2 * (c + d) + if (c + 2 * d) % 3 = 0 ∧ d = 0 ∨ (c + 2 * d) % 3 = 1 ∧ c = 0 then 1 else 0) <
        2 * (a + b) +
          if (a + 2 * b) % 3 = 0 ∧ b = 0 ∨ (a + 2 * b) % 3 = 1 ∧ a = 0 then 1 else 0 := by
    by_cases h0 : (a + 2 * b) % 3 = 0
    · obtain rfl | ⟨b, rfl⟩ : b = 0 ∨ ∃ b', b = b' + 1 :=
        (Nat.eq_zero_or_eq_succ_pred b).imp id fun h => ⟨_, h⟩
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        exact ⟨a, 1, by omega, by omega, by omega, by split_ifs <;> omega⟩
      · exact ⟨a, b, by omega, by omega, by omega, by split_ifs <;> omega⟩
    · obtain rfl | ⟨a, rfl⟩ : a = 0 ∨ ∃ a', a = a' + 1 :=
        (Nat.eq_zero_or_eq_succ_pred a).imp id fun h => ⟨_, h⟩
      · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        exact ⟨1, b, by omega, by omega, by omega, by split_ifs <;> omega⟩
      · exact ⟨a, b, by omega, by omega, by omega, by split_ifs <;> omega⟩
  refine ⟨⟨(⟨c, by omega⟩, ⟨d, by omega⟩), hm, hm'⟩, ?_, hf⟩
  have e : (principalGraph k).adj ⟨(⟨a, ha⟩, ⟨b, hb⟩), hl, hl'⟩
      ⟨(⟨c, by omega⟩, ⟨d, by omega⟩), hm, hm'⟩ = 1 := by
    refine (SimpleGraph.adjMatrix_apply _ _ _).trans (if_pos ?_)
    simp only [SimpleGraph.fromRel_adj, ne_eq, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
    omega
  rw [e]
  exact one_ne_zero

/-- **The Perron–Frobenius vector of the principal graph of `su(3)` at level `k`**: its entry at the
label `(a, b)` is the quantum dimension `[a + 1] [b + 1] [a + b + 2] / [2]`. -/
theorem perronVector_principalGraph (l : Vertex k) :
    PointedGraph.perronVector (principalGraph k) (isConnected_principalGraph k) l =
      sin ((l.1.1.val + 1) * (π / (k + 3))) * sin ((l.1.2.val + 1) * (π / (k + 3))) *
        sin ((l.1.1.val + l.1.2.val + 2) * (π / (k + 3))) /
        (sin (π / (k + 3)) ^ 2 * sin (2 * (π / (k + 3)))) := by
  have h0 : sineProduct k 0 0 = sin (π / (k + 3)) ^ 2 * sin (2 * (π / (k + 3))) := by
    simp only [sineProduct, Int.cast_zero, zero_add, one_mul]
    ring_nf
  have hpos := fun m : Vertex k => sineProduct_pos (k := k) (Int.natCast_nonneg m.1.1.val)
    (Int.natCast_nonneg m.1.2.val) (by exact_mod_cast m.2.1)
  have hpos0 : 0 < sineProduct k 0 0 := sineProduct_pos le_rfl le_rfl (by simp)
  refine (congrFun (PointedGraph.perronVector_eq (δ := 1 + 2 * cos (2 * (π / (k + 3))))
    (isConnected_principalGraph k)
    (d := fun m => sineProduct k m.1.1.val m.1.2.val / sineProduct k 0 0)
    (fun m => div_pos (hpos m) hpos0) (div_self hpos0.ne') fun m => ?_) l).trans ?_
  · simp only [← mul_div_assoc, ← Finset.sum_div, sum_adj_mul_sineProduct]
  · rw [h0, sineProduct, Int.cast_natCast, Int.cast_natCast, ← add_mul,
      show (l.1.1.val : ℝ) + 1 + (l.1.2.val + 1) = l.1.1.val + l.1.2.val + 2 by ring]

end Published2.SuThree
