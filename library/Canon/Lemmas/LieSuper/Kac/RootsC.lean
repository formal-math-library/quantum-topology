/-
Simple roots of the root set of `osp(2|2n)`.
-/
import Canon.Lemmas.LieSuper.Kac.ChevalleyOfRoots

/-!
# Simple roots of the root set of `osp(2|2n)`

A set of vectors of the shape of the roots of `osp(2|2n)`: in terms of a vector `ε` and
vectors `δ 0, …, δ (n - 1)`, orthogonal for a bilinear form, of square `s` and `-s`, the even
ones are the `±δ k ± δ l` (`k ≠ l`) and the `±2 δ k`, the odd ones are the `±ε ± δ k`.  The
vectors `ε - δ 0`, `δ 0 - δ 1`, …, `δ (n - 2) - δ (n - 1)`, `2 δ (n - 1)` are simple roots of
it: the first one is odd and the others are even, the matrix of their pairings is `s` times
`LieSuperalgebraB.gramC`, and every member of the set or its opposite is reached from them by
adding simple roots one after the other without leaving the set.

## Main statement

* `LieSuperalgebraB.exists_isReached_gramC`
-/

namespace LieSuperalgebraB

namespace RootsC

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

/-- The frame `ε, δ 0, …, δ (n - 1)` as a sequence, zero beyond its length. -/
def frame (ε : V) (δ : Fin n → V) : ℕ → V
  | 0 => ε
  | k + 1 => if h : k < n then δ ⟨k, h⟩ else 0

/-- The first vector of the frame. -/
theorem frame_zero (ε : V) (δ : Fin n → V) : frame ε δ 0 = ε :=
  rfl

/-- The other vectors of the frame. -/
theorem frame_succ (ε : V) (δ : Fin n → V) (k : Fin n) : frame ε δ (k.val + 1) = δ k :=
  dif_pos k.2

/-- The simple roots `u 0 - u 1`, …, `u (n - 1) - u n`, `2 u n` of a frame `u 0, …, u n`. -/
def simpleRoot (n : ℕ) (u : ℕ → V) (i : Fin (n + 1)) : V :=
  if i.val < n then u i.val - u (i.val + 1) else u n + u n

/-- The simple roots before the last one are the differences `u p - u (p + 1)`. -/
theorem simpleRoot_of_lt (u : ℕ → V) {p : ℕ} (hp : p < n) :
    simpleRoot n u ⟨p, Nat.lt_succ_of_lt hp⟩ = u p - u (p + 1) :=
  if_pos hp

/-- The last simple root is `2 u n`. -/
theorem simpleRoot_last (u : ℕ → V) : simpleRoot n u (Fin.last n) = u n + u n :=
  if_neg (lt_irrefl n)

variable {u : ℕ → V} {Δ : Set V}

/-- The differences `u p - u q`, `p < q`, are reached. -/
theorem isReached_sub (hsub : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p - u q ∈ Δ) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ n) : IsReached Δ (simpleRoot n u) (u p - u q) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d + 1 := ⟨q - p - 1, by omega⟩
  clear hpq
  induction d with
  | zero =>
    rw [← simpleRoot_of_lt u (show p < n by omega)]
    exact IsReached.base _
  | succ d ih =>
    have h1 : u p - u (p + (d + 1) + 1) =
        (u p - u (p + d + 1)) + simpleRoot n u ⟨p + d + 1, by omega⟩ := by
      rw [simpleRoot_of_lt u (show p + d + 1 < n by omega)]
      abel
    rw [h1]
    refine IsReached.add _ (ih (by omega)) ?_
    rw [← h1]
    exact hsub _ _ (by omega) (by omega) (by omega)

/-- The sums `u p + u q`, `p < q`, are reached. -/
theorem isReached_add (hsub : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p - u q ∈ Δ)
    (hadd : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p + u q ∈ Δ) {p q : ℕ} (hpq : p < q)
    (hq : q ≤ n) : IsReached Δ (simpleRoot n u) (u p + u q) := by
  obtain ⟨d, hd⟩ : ∃ d, d + q = n := ⟨n - q, by omega⟩
  induction d generalizing q with
  | zero =>
    have hqn : q = n := by omega
    have h1 : u p + u q = (u p - u q) + simpleRoot n u (Fin.last n) := by
      rw [simpleRoot_last, hqn]
      abel
    rw [h1]
    refine IsReached.add _ (isReached_sub hsub hpq hq) ?_
    rw [← h1]
    exact hadd _ _ (by omega) hq (by omega)
  | succ d ih =>
    have h1 : u p + u q = (u p + u (q + 1)) + simpleRoot n u ⟨q, by omega⟩ := by
      rw [simpleRoot_of_lt u (show q < n by omega)]
      abel
    rw [h1]
    refine IsReached.add _ (ih (by omega) (by omega) (by omega)) ?_
    rw [← h1]
    exact hadd _ _ (by omega) hq (by omega)

/-- The doubles `2 u p`, `1 ≤ p`, are reached. -/
theorem isReached_two (hsub : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p - u q ∈ Δ)
    (hadd : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p + u q ∈ Δ)
    (htwo : ∀ p, 1 ≤ p → p ≤ n → u p + u p ∈ Δ) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    IsReached Δ (simpleRoot n u) (u p + u p) := by
  rcases Nat.lt_or_ge p n with hlt | hge
  · have h1 : u p + u p = (u p + u (p + 1)) + simpleRoot n u ⟨p, by omega⟩ := by
      rw [simpleRoot_of_lt u hlt]
      abel
    rw [h1]
    refine IsReached.add _ (isReached_add hsub hadd (Nat.lt_succ_self p) hlt) ?_
    rw [← h1]
    exact htwo p hp hpn
  · obtain rfl : p = n := le_antisymm hpn hge
    rw [← simpleRoot_last u]
    exact IsReached.base _

/-- The pairings of the simple roots of an orthogonal frame with squares `s, -s, …, -s`. -/
theorem form_simpleRoot (F : LinearMap.BilinForm K V) (s : K) (hn : 1 ≤ n)
    (hu : ∀ p q, p ≤ n → q ≤ n →
      F (u p) (u q) = if p = q then (if p = 0 then s else -s) else 0) (i j : Fin (n + 1)) :
    F (simpleRoot n u i) (simpleRoot n u j) = s * gramC K n i j := by
  have hi := i.2
  have hj := j.2
  simp only [simpleRoot, gramC, chainGram, Fin.ext_iff]
  by_cases hi' : i.val < n <;> by_cases hj' : j.val < n
  · rw [if_pos hi', if_pos hj']
    simp only [map_sub, LinearMap.sub_apply]
    rw [hu _ _ (by omega) (by omega), hu _ _ (by omega) (by omega),
      hu _ _ (by omega) (by omega), hu _ _ (by omega) (by omega)]
    split_ifs <;> first | omega | contradiction | ring
  · rw [if_pos hi', if_neg hj']
    simp only [map_sub, map_add, LinearMap.sub_apply]
    rw [hu _ _ (by omega) (by omega), hu _ _ (by omega) (by omega)]
    split_ifs <;> first | omega | contradiction | ring
  · rw [if_neg hi', if_pos hj']
    simp only [map_sub, map_add, LinearMap.add_apply]
    rw [hu _ _ (by omega) (by omega), hu _ _ (by omega) (by omega)]
    split_ifs <;> first | omega | contradiction | ring
  · rw [if_neg hi', if_neg hj']
    simp only [map_add, LinearMap.add_apply]
    rw [hu _ _ (by omega) (by omega)]
    split_ifs <;> first | omega | contradiction | ring

end RootsC

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

open RootsC in
/-- **Simple roots of the root set of `osp(2|2n)`.**  Let `ε` and `δ 0, …, δ (n - 1)` be
orthogonal vectors of squares `s` and `-s`, let `D 0` be the set of the vectors `±δ k ± δ l`
(`k ≠ l`) and `±2 δ k`, and `D 1` the set of the vectors `±ε ± δ k`.  Then there are simple
roots: the first one in `D 1` and the others in `D 0`, with pairings `s` times the matrix
`gramC`, such that every member of `D 0 ∪ D 1` or its opposite is reached from them. -/
theorem exists_isReached_gramC (n : ℕ) (hn : 1 ≤ n) (F : LinearMap.BilinForm K V) (s : K)
    (ε : V) (δ : Fin n → V) (hεε : F ε ε = s)
    (hδδ : ∀ k l, F (δ k) (δ l) = if k = l then -s else 0) (hεδ : ∀ k, F ε (δ k) = 0)
    (hδε : ∀ k, F (δ k) ε = 0) (D : ZMod 2 → Set V)
    (h0 : ∀ v, v ∈ D 0 ↔
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
        ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k))
    (h1 : ∀ v, v ∈ D 1 ↔ ∃ k, v = ε + δ k ∨ v = ε - δ k ∨ v = -ε + δ k ∨ v = -ε - δ k) :
    ∃ α : Fin (n + 1) → V, (∀ i, α i ∈ D (parityAt (n + 1) 0 i)) ∧
      (∀ i j, F (α i) (α j) = s * gramC K n i j) ∧
      ∀ β ∈ D 0 ∪ D 1, IsReached (D 0 ∪ D 1) α β ∨ IsReached (D 0 ∪ D 1) α (-β) := by
  set u : ℕ → V := frame ε δ with hu
  have hu0 : u 0 = ε := frame_zero ε δ
  have hus : ∀ (k : ℕ) (h : k < n), u (k + 1) = δ ⟨k, h⟩ := fun k h => frame_succ ε δ ⟨k, h⟩
  have hcase : ∀ p, p ≤ n → p = 0 ∨ ∃ k, ∃ h : k < n, p = k + 1 := by
    intro p hp
    rcases p with _ | p
    · exact Or.inl rfl
    · exact Or.inr ⟨p, by omega, rfl⟩
  have hsub : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p - u q ∈ D 0 ∪ D 1 := by
    intro p q hp hq hpq
    rcases hcase p hp with rfl | ⟨k, hk, rfl⟩ <;> rcases hcase q hq with rfl | ⟨l, hl, rfl⟩
    · exact absurd rfl hpq
    · rw [hu0, hus l hl]
      exact Or.inr ((h1 _).mpr ⟨_, Or.inr (Or.inl rfl)⟩)
    · rw [hu0, hus k hk]
      exact Or.inr ((h1 _).mpr ⟨⟨k, hk⟩, Or.inr (Or.inr (Or.inl (by abel)))⟩)
    · rw [hus k hk, hus l hl]
      have hkl : (⟨k, hk⟩ : Fin n) ≠ ⟨l, hl⟩ := fun h => hpq (by rw [Fin.mk.inj h])
      exact Or.inl ((h0 _).mpr (Or.inl ⟨_, _, hkl, Or.inr (Or.inl rfl)⟩))
  have hadd : ∀ p q, p ≤ n → q ≤ n → p ≠ q → u p + u q ∈ D 0 ∪ D 1 := by
    intro p q hp hq hpq
    rcases hcase p hp with rfl | ⟨k, hk, rfl⟩ <;> rcases hcase q hq with rfl | ⟨l, hl, rfl⟩
    · exact absurd rfl hpq
    · rw [hu0, hus l hl]
      exact Or.inr ((h1 _).mpr ⟨_, Or.inl rfl⟩)
    · rw [hu0, hus k hk]
      exact Or.inr ((h1 _).mpr ⟨⟨k, hk⟩, Or.inl (by abel)⟩)
    · rw [hus k hk, hus l hl]
      have hkl : (⟨k, hk⟩ : Fin n) ≠ ⟨l, hl⟩ := fun h => hpq (by rw [Fin.mk.inj h])
      exact Or.inl ((h0 _).mpr (Or.inl ⟨_, _, hkl, Or.inl rfl⟩))
  have htwo : ∀ p, 1 ≤ p → p ≤ n → u p + u p ∈ D 0 ∪ D 1 := by
    intro p hp1 hp
    rcases hcase p hp with rfl | ⟨k, hk, rfl⟩
    · omega
    · rw [hus k hk]
      exact Or.inl ((h0 _).mpr (Or.inr ⟨_, Or.inl (two_smul K _).symm⟩))
  have hform : ∀ p q, p ≤ n → q ≤ n →
      F (u p) (u q) = if p = q then (if p = 0 then s else -s) else 0 := by
    intro p q hp hq
    rcases hcase p hp with rfl | ⟨k, hk, rfl⟩ <;> rcases hcase q hq with rfl | ⟨l, hl, rfl⟩
    · rw [hu0, hεε, if_pos rfl, if_pos rfl]
    · rw [hu0, hus l hl, hεδ, if_neg (by omega)]
    · rw [hu0, hus k hk, hδε, if_neg (by omega)]
    · rw [hus k hk, hus l hl, hδδ]
      simp only [Fin.mk.injEq, Nat.add_right_cancel_iff, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, if_false]
  have Rsub : ∀ {p q : ℕ}, p < q → q ≤ n →
      IsReached (D 0 ∪ D 1) (simpleRoot n u) (u p - u q) := fun hpq hq =>
    isReached_sub hsub hpq hq
  have Radd : ∀ {p q : ℕ}, p < q → q ≤ n →
      IsReached (D 0 ∪ D 1) (simpleRoot n u) (u p + u q) := fun hpq hq =>
    isReached_add hsub hadd hpq hq
  have Rtwo : ∀ {p : ℕ}, 1 ≤ p → p ≤ n →
      IsReached (D 0 ∪ D 1) (simpleRoot n u) (u p + u p) := fun hp hpn =>
    isReached_two hsub hadd htwo hp hpn
  refine ⟨simpleRoot n u, fun i => ?_, form_simpleRoot F s hn hform, fun β hβ => ?_⟩
  · rcases i with ⟨i, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hp : parityAt (n + 1) 0 ⟨0, hi⟩ = 1 := if_pos rfl
      rw [hp, simpleRoot_of_lt u (show 0 < n by omega), hu0, hus 0 (by omega)]
      exact (h1 _).mpr ⟨_, Or.inr (Or.inl rfl)⟩
    · have hp : parityAt (n + 1) 0 ⟨i, hi⟩ = 0 := if_neg (by simpa using hpos.ne')
      rw [hp]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rcases Nat.lt_or_ge (k + 1) n with hlt | hge
      · rw [simpleRoot_of_lt u hlt, hus k (by omega), hus (k + 1) hlt]
        exact (h0 _).mpr (Or.inl ⟨_, _, by simp [Fin.ext_iff], Or.inr (Or.inl rfl)⟩)
      · obtain rfl : n = k + 1 := by omega
        rw [show (⟨k + 1, hi⟩ : Fin (k + 1 + 1)) = Fin.last (k + 1) from rfl, simpleRoot_last,
          hus k (by omega)]
        exact (h0 _).mpr (Or.inr ⟨_, Or.inl (two_smul K _).symm⟩)
  · rcases hβ with hβ | hβ
    · rcases (h0 β).mp hβ with ⟨k, l, hkl, rfl | rfl | rfl⟩ | ⟨k, rfl | rfl⟩
      · rw [← hus k k.2, ← hus l l.2]
        rcases lt_or_gt_of_ne (fun h => hkl (Fin.ext h) : k.val ≠ l.val) with h | h
        · exact Or.inl (Radd (by omega) (by omega))
        · rw [add_comm (u (k.val + 1))]
          exact Or.inl (Radd (by omega) (by omega))
      · rw [← hus k k.2, ← hus l l.2]
        rcases lt_or_gt_of_ne (fun h => hkl (Fin.ext h) : k.val ≠ l.val) with h | h
        · exact Or.inl (Rsub (by omega) (by omega))
        · rw [neg_sub]
          exact Or.inr (Rsub (by omega) (by omega))
      · rw [← hus k k.2, ← hus l l.2]
        have e : -(-u (k.val + 1) - u (l.val + 1)) = u (k.val + 1) + u (l.val + 1) := by abel
        rw [e]
        rcases lt_or_gt_of_ne (fun h => hkl (Fin.ext h) : k.val ≠ l.val) with h | h
        · exact Or.inr (Radd (by omega) (by omega))
        · rw [add_comm (u (k.val + 1))]
          exact Or.inr (Radd (by omega) (by omega))
      · rw [two_smul, ← hus k k.2]
        exact Or.inl (Rtwo (by omega) (by omega))
      · rw [neg_neg, two_smul, ← hus k k.2]
        exact Or.inr (Rtwo (by omega) (by omega))
    · rcases (h1 β).mp hβ with ⟨k, rfl | rfl | rfl | rfl⟩
      · rw [← hu0, ← hus k k.2]
        exact Or.inl (Radd (by omega) (by omega))
      · rw [← hu0, ← hus k k.2]
        exact Or.inl (Rsub (by omega) (by omega))
      · rw [← hu0, ← hus k k.2]
        have e : -(-u 0 + u (k.val + 1)) = u 0 - u (k.val + 1) := by abel
        rw [e]
        exact Or.inr (Rsub (by omega) (by omega))
      · rw [← hu0, ← hus k k.2]
        have e : -(-u 0 - u (k.val + 1)) = u 0 + u (k.val + 1) := by abel
        rw [e]
        exact Or.inr (Radd (by omega) (by omega))

end LieSuperalgebraB
