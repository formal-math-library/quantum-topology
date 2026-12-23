/-
The distinguished simple roots of the root system of `osp(2m | 2n)`.
-/
import Canon.Lemmas.LieSuper.Kac.ChevalleyOfRoots

/-!
# The simple roots of `osp(2m | 2n)`

Let `w 0, …, w (N - 1)` be vectors, `N = n + m` with `m ≥ 2`, the first `n` standing for
`δ_1, …, δ_n` and the last `m` for `ε_1, …, ε_m`.  The roots of `osp(2m | 2n)` are the vectors
`± w i ± w j` for `i ≠ j` and `± 2 w i` for `i < n`.  The distinguished simple roots are
`w 0 - w 1, …, w (N - 2) - w (N - 1), w (N - 2) + w (N - 1)` (`LieSuperalgebraB.ospEvenRoot`).
This file shows, for any set `D` that contains the listed positive roots, that every positive
root is reached from the simple roots by adding simple roots without leaving `D`
(`LieSuperalgebraB.IsReached`), and computes the Gram matrix of the simple roots for a form with
`(w i, w i) = -s` for `i < n`, `(w i, w i) = s` for `n ≤ i` and `(w i, w j) = 0` for `i ≠ j`: it
is `s` times `LieSuperalgebraB.gramD`.

## Main statements

* `LieSuperalgebraB.isReached_ospEvenRoot_sub`, `isReached_ospEvenRoot_add`,
  `isReached_ospEvenRoot_two_nsmul`: the positive roots are reached.
* `LieSuperalgebraB.isReached_ospEvenRoot_or_neg`: every root or its opposite is reached.
* `LieSuperalgebraB.form_ospEvenRoot`: the Gram matrix.
-/

namespace LieSuperalgebraB

variable {V : Type*} [AddCommGroup V]

/-- The distinguished simple roots `w 0 - w 1, …, w (N - 2) - w (N - 1), w (N - 2) + w (N - 1)`
of `osp(2m | 2n)`, `N = n + m`, for vectors `w 0 = δ_1, …, w (n - 1) = δ_n` and
`w n = ε_1, …, w (N - 1) = ε_m`. -/
def ospEvenRoot (w : ℕ → V) (N : ℕ) : Fin N → V := fun k =>
  if k.val + 1 < N then w k.val - w (k.val + 1) else w (N - 2) + w (N - 1)

/-- The simple root with index `k`, for `k + 1 < N`, is `w k - w (k + 1)`. -/
theorem ospEvenRoot_of_lt (w : ℕ → V) {N k : ℕ} (hk : k + 1 < N) :
    ospEvenRoot w N ⟨k, Nat.lt_of_succ_lt hk⟩ = w k - w (k + 1) :=
  if_pos hk

/-- The last of the `M + 2` simple roots is `w M + w (M + 1)`. -/
theorem ospEvenRoot_last (w : ℕ → V) (M : ℕ) :
    ospEvenRoot w (M + 2) (Fin.last (M + 1)) = w M + w (M + 1) :=
  if_neg (lt_irrefl (M + 2))

variable {w : ℕ → V} {N : ℕ} {D : Set V}

/-- The roots `w i - w j`, `i < j`, are reached from the simple roots. -/
theorem isReached_ospEvenRoot_sub (hsub : ∀ i j, i < j → j < N → w i - w j ∈ D) {i j : ℕ}
    (hij : i < j) (hj : j < N) : IsReached D (ospEvenRoot w N) (w i - w j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [← ospEvenRoot_of_lt w hj]
    exact IsReached.base _
  | succ j hij ih =>
    have h1 : w i - w (j + 1) = w i - w j + ospEvenRoot w N ⟨j, Nat.lt_of_succ_lt hj⟩ := by
      rw [ospEvenRoot_of_lt w hj]
      abel
    rw [h1]
    refine IsReached.add _ (ih (Nat.lt_of_succ_lt hj)) ?_
    rw [← h1]
    exact hsub i (j + 1) (by omega) hj

/-- The roots `w i + w j`, `i < j`, are reached from the simple roots. -/
theorem isReached_ospEvenRoot_add (hsub : ∀ i j, i < j → j < N → w i - w j ∈ D)
    (hadd : ∀ i j, i < j → j < N → w i + w j ∈ D) {i j : ℕ} (hij : i < j) (hj : j < N) :
    IsReached D (ospEvenRoot w N) (w i + w j) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have key : ∀ d j, j + d = M + 1 → i < j → IsReached D (ospEvenRoot w (M + 2)) (w i + w j) := by
    intro d
    induction d with
    | zero =>
      intro j hjM hij
      obtain rfl : j = M + 1 := by omega
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hi | rfl
      · have h1 : w i + w (M + 1) = w i - w M + ospEvenRoot w (M + 2) (Fin.last (M + 1)) := by
          rw [ospEvenRoot_last]
          abel
        rw [h1]
        refine IsReached.add _ (isReached_ospEvenRoot_sub hsub hi (by omega)) ?_
        rw [← h1]
        exact hadd i (M + 1) hij (by omega)
      · rw [← ospEvenRoot_last]
        exact IsReached.base _
    | succ d ih =>
      intro j hjM hij
      have hj' : j + 1 < M + 2 := by omega
      have h1 : w i + w j =
          w i + w (j + 1) + ospEvenRoot w (M + 2) ⟨j, Nat.lt_of_succ_lt hj'⟩ := by
        rw [ospEvenRoot_of_lt w hj']
        abel
      rw [h1]
      refine IsReached.add _ (ih (j + 1) (by omega) (by omega)) ?_
      rw [← h1]
      exact hadd i j hij (by omega)
  exact key (M + 1 - j) j (by omega) hij

/-- The roots `2 w i`, `i + 1 < N`, that lie in `D` are reached from the simple roots. -/
theorem isReached_ospEvenRoot_two_nsmul (hsub : ∀ i j, i < j → j < N → w i - w j ∈ D)
    (hadd : ∀ i j, i < j → j < N → w i + w j ∈ D) {i : ℕ} (hi : i + 1 < N)
    (htwo : 2 • w i ∈ D) : IsReached D (ospEvenRoot w N) (2 • w i) := by
  have h1 : 2 • w i = w i + w (i + 1) + ospEvenRoot w N ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    rw [ospEvenRoot_of_lt w hi, two_nsmul]
    abel
  rw [h1]
  refine IsReached.add _ (isReached_ospEvenRoot_add hsub hadd (Nat.lt_succ_self i) hi) ?_
  rw [← h1]
  exact htwo

/-- Every root of `osp(2m | 2n)` or its opposite is reached from the distinguished simple
roots. -/
theorem isReached_ospEvenRoot_or_neg {n : ℕ} (hn : n + 2 ≤ N)
    (hsub : ∀ i j, i < j → j < N → w i - w j ∈ D)
    (hadd : ∀ i j, i < j → j < N → w i + w j ∈ D) (htwo : ∀ i, i < n → 2 • w i ∈ D)
    (hD : ∀ v ∈ D, (∃ i j, i < j ∧ j < N ∧
        (v = w i - w j ∨ v = -(w i - w j) ∨ v = w i + w j ∨ v = -(w i + w j))) ∨
      ∃ i, i < n ∧ (v = 2 • w i ∨ v = -(2 • w i))) {v : V} (hv : v ∈ D) :
    IsReached D (ospEvenRoot w N) v ∨ IsReached D (ospEvenRoot w N) (-v) := by
  rcases hD v hv with ⟨i, j, hij, hj, rfl | rfl | rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · exact Or.inl (isReached_ospEvenRoot_sub hsub hij hj)
  · exact Or.inr (by rw [neg_neg]; exact isReached_ospEvenRoot_sub hsub hij hj)
  · exact Or.inl (isReached_ospEvenRoot_add hsub hadd hij hj)
  · exact Or.inr (by rw [neg_neg]; exact isReached_ospEvenRoot_add hsub hadd hij hj)
  · exact Or.inl (isReached_ospEvenRoot_two_nsmul hsub hadd (by omega) (htwo i hi))
  · exact Or.inr (by
      rw [neg_neg]
      exact isReached_ospEvenRoot_two_nsmul hsub hadd (by omega) (htwo i hi))

/-- The Gram matrix of the distinguished simple roots of `osp(2m | 2n)` for a form with
`(w i, w i) = -s` for `i < n`, `(w i, w i) = s` for `n ≤ i` and `(w i, w j) = 0` for `i ≠ j`. -/
theorem form_ospEvenRoot {K : Type*} [Field K] [Module K V] (F : LinearMap.BilinForm K V) {s : K}
    {m n : ℕ} (hm : 2 ≤ m)
    (hF : ∀ p q, p < n + m → q < n + m →
      F (w p) (w q) = if p = q then (if p < n then -s else s) else 0)
    (i j : Fin (n + m)) :
    F (ospEvenRoot w (n + m) i) (ospEvenRoot w (n + m) j) = s * gramD K m n i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hij : i = j ↔ i.val = j.val := Fin.ext_iff
  simp only [ospEvenRoot, gramD, hij]
  have h1 : i.val + 1 < n + m ∨ i.val + 1 = n + m := by omega
  have h2 : j.val + 1 < n + m ∨ j.val + 1 = n + m := by omega
  have h3 : i.val = j.val ∨ i.val + 1 = j.val ∨ i.val + 2 = j.val ∨ i.val + 3 ≤ j.val ∨
      j.val + 1 = i.val ∨ j.val + 2 = i.val ∨ j.val + 3 ≤ i.val := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    first
    | omega
    | (simp (disch := omega) only [if_pos, if_neg, map_sub, map_add, LinearMap.sub_apply,
        LinearMap.add_apply, hF]
       (try split_ifs) <;> first | omega | contradiction | ring)

end LieSuperalgebraB
