/-
The simple roots of the orthosymplectic root systems of type `B`.
-/
import Canon.Lemmas.LieSuper.Kac.ChevalleyOfRoots

/-!
# Simple roots of the root system of `osp(2m + 1 | 2n)`

Let `ε_1, …, ε_m` and `δ_1, …, δ_n`, `n ≥ 1`, be two orthogonal families of vectors, orthogonal
to each other, of norms `s` and `-s` for a bilinear form.  The set of the vectors `± ε_i ± ε_j`,
`± ε_i`, `± δ_k ± δ_l`, `± 2 δ_k` (the even roots) and `± ε_i ± δ_k`, `± δ_k` (the odd roots) has
a system of simple roots: a family of roots whose Gram matrix is `s` times
`LieSuperalgebraB.gramB`, with only the node `n - 1` odd, from which every root or its opposite
is reached.  The proof takes the family
`δ_1 - δ_2, …, δ_(n-1) - δ_n, δ_n - ε_1, ε_1 - ε_2, …, ε_(m-1) - ε_m, ε_m`.

## Main statements

* `LieSuperalgebraB.exists_isReached_gramB`: the simple roots of type `B`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The differences `u p - u q`, `p < q ≤ N`, of a sequence of vectors are reached from the
family of the differences `u p - u (p + 1)`, `p < N`, when they lie in the set `Δ`. -/
theorem isReached_sub_of_lt {N : ℕ} {Δ : Set V} (u : ℕ → V)
    (hsub : ∀ p q, p < q → q ≤ N → u p - u q ∈ Δ) {p q : ℕ} (hpq : p < q) (hq : q ≤ N) :
    IsReached Δ (fun i : Fin N => u i - u (i + 1)) (u p - u q) := by
  induction q, hpq using Nat.le_induction with
  | base => exact IsReached.base (α := fun i : Fin N => u i - u (i + 1)) ⟨p, by omega⟩
  | succ q hpq ih =>
    have h1 : u p - u q + (u q - u (q + 1)) = u p - u (q + 1) := by abel
    have h2 := IsReached.add (α := fun i : Fin N => u i - u (i + 1)) ⟨q, by omega⟩
      (ih (by omega)) (by rw [h1]; exact hsub p (q + 1) (by omega) hq)
    rwa [h1] at h2

/-- The sums `u p + u q`, `p < q ≤ N`, of a sequence of vectors with `u N = 0` are reached from
the family of the differences `u p - u (p + 1)`, `p < N`, when they and the differences lie in
the set `Δ`. -/
theorem isReached_add_of_lt {N : ℕ} {Δ : Set V} (u : ℕ → V) (hN : u N = 0)
    (hsub : ∀ p q, p < q → q ≤ N → u p - u q ∈ Δ)
    (hadd : ∀ p q, p < q → q < N → u p + u q ∈ Δ) {p q : ℕ} (hpq : p < q) (hq : q ≤ N) :
    IsReached Δ (fun i : Fin N => u i - u (i + 1)) (u p + u q) := by
  have key : ∀ k q, q + k = N → p < q →
      IsReached Δ (fun i : Fin N => u i - u (i + 1)) (u p + u q) := by
    intro k
    induction k with
    | zero =>
      intro q hqN hpq
      obtain rfl : q = N := by omega
      have h := isReached_sub_of_lt u hsub hpq le_rfl
      rwa [hN, sub_zero, ← add_zero (u p), ← hN] at h
    | succ k ih =>
      intro q hqN hpq
      have h1 : u p + u (q + 1) + (u q - u (q + 1)) = u p + u q := by abel
      have h2 := IsReached.add (α := fun i : Fin N => u i - u (i + 1)) ⟨q, by omega⟩
        (ih (q + 1) (by omega) (by omega)) (by rw [h1]; exact hadd p q hpq (by omega))
      rwa [h1] at h2
  exact key (N - q) q (by omega) hpq

/-- **Simple roots of type `B`.**  Let `ε` and `δ` be orthogonal families of `m` and of `n ≥ 1`
vectors of norms `s` and `-s` for the form `F`, orthogonal to each other, and let the even roots
`D 0` be the vectors `± ε_i ± ε_j`, `± ε_i`, `± δ_k ± δ_l`, `± 2 δ_k` and the odd roots `D 1` the
vectors `± ε_i ± δ_k`, `± δ_k`.  Then there is a family of roots with only the node `n - 1` odd,
with Gram matrix `s` times `gramB`, from which every root or its opposite is reached. -/
theorem exists_isReached_gramB (m n : ℕ) (hn : 1 ≤ n) (F : LinearMap.BilinForm K V) (s : K)
    (ε : Fin m → V) (δ : Fin n → V)
    (hεε : ∀ i j, F (ε i) (ε j) = if i = j then s else 0)
    (hδδ : ∀ k l, F (δ k) (δ l) = if k = l then -s else 0)
    (hεδ : ∀ i k, F (ε i) (δ k) = 0) (hδε : ∀ k i, F (δ k) (ε i) = 0)
    (D : ZMod 2 → Set V)
    (h0 : ∀ v, v ∈ D 0 ↔
      (∃ i j, i ≠ j ∧ (v = ε i + ε j ∨ v = ε i - ε j ∨ v = -ε i - ε j)) ∨
      (∃ i, v = ε i ∨ v = -ε i) ∨
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
      (∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k)))
    (h1 : ∀ v, v ∈ D 1 ↔
      (∃ i k, v = ε i + δ k ∨ v = ε i - δ k ∨ v = -ε i + δ k ∨ v = -ε i - δ k) ∨
      (∃ k, v = δ k ∨ v = -δ k)) :
    ∃ α : Fin (n + m) → V, (∀ i, α i ∈ D (parityAt (n + m) (n - 1) i)) ∧
      (∀ i j, F (α i) (α j) = s * gramB K m n i j) ∧
      ∀ β ∈ D 0 ∪ D 1, IsReached (D 0 ∪ D 1) α β ∨ IsReached (D 0 ∪ D 1) α (-β) := by
  -- the frame `δ_0, …, δ_(n-1), ε_0, …, ε_(m-1), 0, …`
  obtain ⟨u, huδ, huε, hu0⟩ : ∃ u : ℕ → V, (∀ k : Fin n, u k = δ k) ∧
      (∀ i : Fin m, u (n + i) = ε i) ∧ ∀ p, n + m ≤ p → u p = 0 := by
    refine ⟨fun p => if h : p < n then δ ⟨p, h⟩ else if h' : p - n < m then ε ⟨p - n, h'⟩ else 0,
      fun k => ?_, fun i => ?_, fun p hp => ?_⟩
    · simp
    · have h : ¬ (n + i.val < n) := by omega
      simp [h]
    · have h : ¬ (p < n) := by omega
      have h' : ¬ (p - n < m) := by omega
      simp [h, h']
  have hcase : ∀ p, p < n + m → (∃ k : Fin n, p = k.val) ∨ ∃ i : Fin m, p = n + i.val := by
    intro p hp
    by_cases h : p < n
    · exact Or.inl ⟨⟨p, h⟩, rfl⟩
    · exact Or.inr ⟨⟨p - n, by omega⟩, by simp only; omega⟩
  -- the roots in the frame
  have hM1 : ∀ p q, p ≠ q → p < n + m → q < n + m → u p - u q ∈ D 0 ∪ D 1 := by
    intro p q hpq hp hq
    rcases hcase p hp with ⟨k, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcase q hq with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · rw [huδ, huδ]
      exact Or.inl ((h0 _).mpr (Or.inr (Or.inr (Or.inl
        ⟨k, l, fun h => hpq (by rw [h]), Or.inr (Or.inl rfl)⟩))))
    · rw [huδ, huε]
      exact Or.inr ((h1 _).mpr (Or.inl ⟨j, k, Or.inr (Or.inr (Or.inl (by abel)))⟩))
    · rw [huε, huδ]
      exact Or.inr ((h1 _).mpr (Or.inl ⟨i, l, Or.inr (Or.inl rfl)⟩))
    · rw [huε, huε]
      exact Or.inl ((h0 _).mpr (Or.inl ⟨i, j, fun h => hpq (by rw [h]), Or.inr (Or.inl rfl)⟩))
  have hM2 : ∀ p, p < n + m → u p ∈ D 0 ∪ D 1 := by
    intro p hp
    rcases hcase p hp with ⟨k, rfl⟩ | ⟨i, rfl⟩
    · rw [huδ]
      exact Or.inr ((h1 _).mpr (Or.inr ⟨k, Or.inl rfl⟩))
    · rw [huε]
      exact Or.inl ((h0 _).mpr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩)))
  have hM3 : ∀ p q, p ≠ q → p < n + m → q < n + m → u p + u q ∈ D 0 ∪ D 1 := by
    intro p q hpq hp hq
    rcases hcase p hp with ⟨k, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcase q hq with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · rw [huδ, huδ]
      exact Or.inl ((h0 _).mpr (Or.inr (Or.inr (Or.inl
        ⟨k, l, fun h => hpq (by rw [h]), Or.inl rfl⟩))))
    · rw [huδ, huε]
      exact Or.inr ((h1 _).mpr (Or.inl ⟨j, k, Or.inl (by abel)⟩))
    · rw [huε, huδ]
      exact Or.inr ((h1 _).mpr (Or.inl ⟨i, l, Or.inl rfl⟩))
    · rw [huε, huε]
      exact Or.inl ((h0 _).mpr (Or.inl ⟨i, j, fun h => hpq (by rw [h]), Or.inl rfl⟩))
  have hM4 : ∀ p, p < n → (2 : K) • u p ∈ D 0 ∪ D 1 := by
    intro p hp
    have h := huδ ⟨p, hp⟩
    simp only at h
    rw [h]
    exact Or.inl ((h0 _).mpr (Or.inr (Or.inr (Or.inr ⟨_, Or.inl rfl⟩))))
  have hsub : ∀ p q, p < q → q ≤ n + m → u p - u q ∈ D 0 ∪ D 1 := by
    intro p q hpq hq
    rcases hq.lt_or_eq with hq | rfl
    · exact hM1 p q (by omega) (by omega) hq
    · rw [hu0 _ le_rfl, sub_zero]
      exact hM2 p hpq
  refine ⟨fun i => u i - u (i + 1), fun i => ?_, fun i j => ?_, ?_⟩
  · -- the parities
    show u i - u (i.val + 1) ∈ D (parityAt (n + m) (n - 1) i)
    rw [parityAt]
    by_cases hi : i.val = n - 1
    · rw [if_pos hi]
      have hi' : u i = δ ⟨n - 1, by omega⟩ := by rw [← huδ, hi]
      by_cases hm : m = 0
      · rw [hu0 (i + 1) (by omega), sub_zero, hi']
        exact (h1 _).mpr (Or.inr ⟨_, Or.inl rfl⟩)
      · have hi'' : u (i + 1) = ε ⟨0, by omega⟩ := by
          rw [← huε]
          exact congrArg u (by simp only; omega)
        rw [hi', hi'']
        exact (h1 _).mpr (Or.inl ⟨_, _, Or.inr (Or.inr (Or.inl (by abel)))⟩)
    · rw [if_neg hi]
      by_cases hlt : i.val + 1 < n
      · have h2 := huδ ⟨i, by omega⟩
        have h3 := huδ ⟨i + 1, hlt⟩
        simp only at h2 h3
        rw [h2, h3]
        exact (h0 _).mpr (Or.inr (Or.inr (Or.inl
          ⟨_, _, fun h => by simpa using congrArg Fin.val h, Or.inr (Or.inl rfl)⟩)))
      · have h2 : u i = ε ⟨i - n, by omega⟩ := by
          rw [← huε]
          exact congrArg u (by simp only; omega)
        by_cases hlast : i.val + 1 = n + m
        · rw [hu0 (i + 1) (by omega), sub_zero, h2]
          exact (h0 _).mpr (Or.inr (Or.inl ⟨_, Or.inl rfl⟩))
        · have h3 : u (i + 1) = ε ⟨i + 1 - n, by omega⟩ := by
            rw [← huε]
            exact congrArg u (by simp only; omega)
          rw [h2, h3]
          exact (h0 _).mpr (Or.inl ⟨_, _, fun h => by
            have := congrArg Fin.val h
            simp only at this
            omega, Or.inr (Or.inl rfl)⟩)
  · -- the Gram matrix
    have hF : ∀ p q, F (u p) (u q) =
        if p = q then (if p < n then -s else if p < n + m then s else 0) else 0 := by
      intro p q
      by_cases hp : p < n + m
      · by_cases hq : q < n + m
        · rcases hcase p hp with ⟨k, rfl⟩ | ⟨i, rfl⟩ <;>
            rcases hcase q hq with ⟨l, rfl⟩ | ⟨j, rfl⟩
          · rw [huδ, huδ, hδδ]
            simp [Fin.val_inj]
          · rw [huδ, huε, hδε, if_neg (by omega)]
          · rw [huε, huδ, hεδ, if_neg (by omega)]
          · rw [huε, huε, hεε]
            simp [Fin.val_inj]
        · rw [hu0 q (by omega), map_zero, if_neg (by omega)]
      · rw [hu0 p (by omega), map_zero, LinearMap.zero_apply]
        split_ifs <;> first | rfl | omega
    have hd : ∀ p, p < n + m →
        (if p < n then -s else if p < n + m then s else 0) +
          (if p + 1 < n then -s else if p + 1 < n + m then s else 0) =
        s * (if p + 1 < n then -2 else if p + 1 = n then (if m = 0 then -1 else 0)
          else if p + 1 < n + m then 2 else 1) := by
      intro p hp
      split_ifs <;> first | omega | ring
    have ho : ∀ p, p + 1 < n + m →
        -(if p + 1 < n then -s else if p + 1 < n + m then s else 0) =
        s * (if p + 1 < n then 1 else -1) := by
      intro p hp
      split_ifs <;> first | omega | ring
    show F (u i - u (i.val + 1)) (u j - u (j.val + 1)) = s * gramB K m n i j
    simp only [map_sub, LinearMap.sub_apply, hF, gramB, chainGram, Fin.ext_iff]
    by_cases hij : i.val = j.val
    · rw [if_pos hij, if_neg (show ¬ (i.val + 1 = j.val) by omega),
        if_neg (show ¬ (i.val = j.val + 1) by omega),
        if_pos (show i.val + 1 = j.val + 1 by omega), if_pos hij, ← hd i i.2]
      ring
    · by_cases hij1 : i.val + 1 = j.val
      · rw [if_neg hij, if_pos hij1, if_neg (show ¬ (i.val = j.val + 1) by omega),
          if_neg (show ¬ (i.val + 1 = j.val + 1) by omega), if_neg hij, if_pos hij1,
          ← ho i (by omega)]
        ring
      · by_cases hij2 : j.val + 1 = i.val
        · rw [if_neg hij, if_neg hij1, if_pos hij2.symm,
            if_neg (show ¬ (i.val + 1 = j.val + 1) by omega), if_neg hij, if_neg hij1,
            if_pos hij2, ← ho j (by omega), hij2]
          ring
        · rw [if_neg hij, if_neg hij1, if_neg (show ¬ (i.val = j.val + 1) by omega),
            if_neg (show ¬ (i.val + 1 = j.val + 1) by omega), if_neg hij, if_neg hij1,
            if_neg hij2]
          ring
  · -- reaching the roots
    have hR1 : ∀ p q, p < q → q ≤ n + m →
        IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) (u p - u q) :=
      fun p q hpq hq => isReached_sub_of_lt u hsub hpq hq
    have hR2 : ∀ p q, p < q → q ≤ n + m →
        IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) (u p + u q) :=
      fun p q hpq hq => isReached_add_of_lt u (hu0 _ le_rfl) hsub
        (fun p q hpq hq => hM3 p q (by omega) (by omega) hq) hpq hq
    have hR3 : ∀ p, p < n + m →
        IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) (u p) := by
      intro p hp
      have h := hR1 p (n + m) hp le_rfl
      rwa [hu0 _ le_rfl, sub_zero] at h
    have hR4 : ∀ p, p < n →
        IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) ((2 : K) • u p) := by
      intro p hp
      have h3 : u p + u (p + 1) + (u p - u (p + 1)) = (2 : K) • u p := by
        rw [two_smul]
        abel
      have h4 := IsReached.add (α := fun i : Fin (n + m) => u i - u (i + 1)) ⟨p, by omega⟩
        (hR2 p (p + 1) (by omega) (by omega)) (by rw [h3]; exact hM4 p hp)
      rwa [h3] at h4
    have hS1 : ∀ p q, p ≠ q → p < n + m → q < n + m →
        IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) (u p - u q) ∨
          IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) (-(u p - u q)) := by
      intro p q hpq hp hq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact Or.inl (hR1 p q hlt hq.le)
      · rw [neg_sub]
        exact Or.inr (hR1 q p hgt hp.le)
    have hS2 : ∀ p q, p ≠ q → p < n + m → q < n + m →
        IsReached (D 0 ∪ D 1) (fun i : Fin (n + m) => u i - u (i + 1)) (u p + u q) := by
      intro p q hpq hp hq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact hR2 p q hlt hq.le
      · rw [add_comm (u p)]
        exact hR2 q p hgt hp.le
    have hne : ∀ i j : Fin m, i ≠ j → n + i.val ≠ n + j.val := fun i j hij h =>
      hij (Fin.ext (by omega))
    have hne' : ∀ k l : Fin n, k ≠ l → k.val ≠ l.val := fun k l hkl h => hkl (Fin.ext h)
    intro β hβ
    rcases hβ with hβ | hβ
    · rcases (h0 β).mp hβ with ⟨i, j, hij, rfl | rfl | rfl⟩ | ⟨i, rfl | rfl⟩ |
        ⟨k, l, hkl, rfl | rfl | rfl⟩ | ⟨k, rfl | rfl⟩
      · rw [← huε, ← huε]
        exact Or.inl (hS2 _ _ (hne i j hij) (by omega) (by omega))
      · rw [← huε, ← huε]
        exact hS1 _ _ (hne i j hij) (by omega) (by omega)
      · rw [← neg_add', neg_neg, ← huε, ← huε]
        exact Or.inr (hS2 _ _ (hne i j hij) (by omega) (by omega))
      · rw [← huε]
        exact Or.inl (hR3 _ (by omega))
      · rw [neg_neg, ← huε]
        exact Or.inr (hR3 _ (by omega))
      · rw [← huδ, ← huδ]
        exact Or.inl (hS2 _ _ (hne' k l hkl) (by omega) (by omega))
      · rw [← huδ, ← huδ]
        exact hS1 _ _ (hne' k l hkl) (by omega) (by omega)
      · rw [← neg_add', neg_neg, ← huδ, ← huδ]
        exact Or.inr (hS2 _ _ (hne' k l hkl) (by omega) (by omega))
      · rw [← huδ]
        exact Or.inl (hR4 _ k.2)
      · rw [neg_neg, ← huδ]
        exact Or.inr (hR4 _ k.2)
    · rcases (h1 β).mp hβ with ⟨i, k, rfl | rfl | rfl | rfl⟩ | ⟨k, rfl | rfl⟩
      · rw [← huε, ← huδ]
        exact Or.inl (hS2 _ _ (by omega) (by omega) (by omega))
      · rw [← huε, ← huδ]
        exact hS1 _ _ (by omega) (by omega) (by omega)
      · rw [neg_add_eq_sub, ← huε, ← huδ]
        exact hS1 _ _ (by omega) (by omega) (by omega)
      · rw [← neg_add', neg_neg, ← huε, ← huδ]
        exact Or.inr (hS2 _ _ (by omega) (by omega) (by omega))
      · rw [← huδ]
        exact Or.inl (hR3 _ (by omega))
      · rw [neg_neg, ← huδ]
        exact Or.inr (hR3 _ (by omega))

end LieSuperalgebraB
