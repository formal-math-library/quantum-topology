/-
Automorphisms of trees that fix no vertex and invert no edge.
-/
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Translations of trees

An automorphism of a tree that fixes no vertex and inverts no edge moves some vertex along a line:
the `n`-th power moves it to distance `n * m`, for a fixed `m > 0`.

## Main result

* `Published3.BassSerre.exists_dist_pow_eq`.
-/

namespace Published3.BassSerre

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- In a tree a vertex has at most one neighbour that is closer to a given vertex. -/
private theorem eq_of_dist_eq (hT : T.IsTree) {u v w₁ w₂ : V} (h₁ : T.Adj w₁ v) (h₂ : T.Adj w₂ v)
    (hd₁ : T.dist u v = T.dist u w₁ + 1) (hd₂ : T.dist u v = T.dist u w₂ + 1) : w₁ = w₂ := by
  obtain ⟨p₁, hp₁⟩ := hT.connected.exists_walk_length_eq_dist u w₁
  obtain ⟨p₂, hp₂⟩ := hT.connected.exists_walk_length_eq_dist u w₂
  have h : p₁.concat h₁ = p₂.concat h₂ :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim
      ⟨_, (p₁.concat h₁).isPath_of_length_eq_dist (by rw [Walk.length_concat, hp₁, hd₁])⟩
      ⟨_, (p₂.concat h₂).isPath_of_length_eq_dist (by rw [Walk.length_concat, hp₂, hd₂])⟩)
  exact (Walk.concat_inj h).1

/-- In a tree a sequence of successive neighbours that never turns back moves away from its first
vertex. -/
private theorem dist_eq_of_forall_ne (hT : T.IsTree) {x : ℕ → V} (hx : ∀ i, T.Adj (x i) (x (i + 1)))
    (hx' : ∀ i, x i ≠ x (i + 2)) (k : ℕ) : T.dist (x 0) (x k) = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact dist_self
    | 1 => exact dist_eq_one_iff_adj.2 (hx 0)
    | k + 2 =>
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have hk : T.Adj (x (k + 1)) (x (k + 2)) := hx (k + 1)
      rcases hT.dist_eq_dist_add_one_of_adj (x 0) hk with h | h
      · exact absurd (eq_of_dist_eq hT (hx k) hk.symm (by omega) h) (hx' k)
      · omega

/-- Two vertices of a walk are not farther apart than their places in the walk. -/
private theorem dist_getVert_le (hT : T.IsTree) {u v : V} (p : T.Walk u v) (i j : ℕ) :
    T.dist (p.getVert i) (p.getVert (i + j)) ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (hT.connected.dist_triangle (v := p.getVert (i + j))).trans (add_le_add ih ?_)
    rcases lt_or_ge (i + j) p.length with h | h
    · exact (dist_eq_one_iff_adj.2 (p.adj_getVert_succ h)).le
    · simp [p.getVert_of_length_le h, ← add_assoc, p.getVert_of_length_le (h.trans (Nat.le_succ _))]

/-- An automorphism of a tree that fixes no vertex and inverts no edge moves some vertex by a
positive distance `m`, and its `n`-th power moves this vertex by the distance `n * m`. -/
theorem exists_dist_pow_eq (hT : T.IsTree) (s : T ≃g T) (h₁ : ∀ v, s v ≠ v)
    (h₂ : ∀ v, T.Adj v (s v) → s (s v) ≠ v) :
    ∃ v m, 0 < m ∧ ∀ n : ℕ, T.dist v ((s ^ n) v) = n * m := by
  have := hT.connected.nonempty
  obtain ⟨v, hv⟩ : ∃ v, ∀ u, T.dist v (s v) ≤ T.dist u (s u) :=
    ⟨_, fun u => Function.argmin_le (fun u => T.dist u (s u)) u⟩
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist v (s v)
  set m := T.dist v (s v) with hm
  have hm0 : 0 < m := hT.connected.pos_dist_of_ne (h₁ v).symm
  let x : ℕ → V := fun i => (s ^ (i / m)) (p.getVert (i % m))
  have hlast : p.getVert m = s v := hlen ▸ p.getVert_length
  have hx : ∀ k r, r ≤ m → x (m * k + r) = (s ^ k) (p.getVert r) := by
    intro k r hr
    rcases hr.lt_or_eq with hr | hr
    · simp [x, Nat.mul_add_div hm0, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
    · rw [hr, ← Nat.mul_succ, hlast]
      simp [x, Nat.mul_div_cancel_left _ hm0, pow_succ, RelIso.mul_apply]
  have hturn : ∀ k, x (m * k + (m + 1)) = (s ^ k) (s (p.getVert 1)) := fun k => by
    rw [← add_assoc, ← Nat.mul_succ, hx _ _ hm0, pow_succ, RelIso.mul_apply]
  have key := dist_eq_of_forall_ne hT (x := x) (fun i => ?_) fun i => ?_
  · have h₀ : x 0 = v := by simpa using hx 0 0 hm0.le
    have hn : ∀ n, x (m * n) = (s ^ n) v := fun n => by simpa using hx n 0 hm0.le
    exact ⟨v, m, hm0, fun n => by rw [← hn, ← h₀, key, mul_comm]⟩
  · have hr := Nat.mod_lt i hm0
    rw [← Nat.div_add_mod i m, add_assoc, hx _ _ hr.le, hx _ _ hr]
    exact (s ^ (i / m)).map_adj_iff.2 (p.adj_getVert_succ (hlen.symm ▸ hr))
  · have hr := Nat.mod_lt i hm0
    rw [← Nat.div_add_mod i m, add_assoc, hx _ _ hr.le]
    generalize i % m = r at hr
    intro h
    rcases Nat.lt_or_ge m (r + 2) with hr' | hr'
    · have hmr : m = r + 1 := by omega
      rw [show r + 2 = m + 1 by omega, hturn] at h
      have h := (s ^ (i / m)).injective h
      rcases r with _ | r
      · rw [hmr] at hlast
        rw [p.getVert_zero, hlast] at h
        exact h₂ v (dist_eq_one_iff_adj.1 (hm.symm.trans hmr)) h.symm
      · have hle := (hv (p.getVert 1)).trans_eq (congrArg _ h.symm)
        have := dist_getVert_le hT p 1 r
        rw [add_comm 1 r] at this
        omega
    · rw [hx _ _ hr'] at h
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) ((s ^ (i / m)).injective h)
      omega

end Published3.BassSerre
