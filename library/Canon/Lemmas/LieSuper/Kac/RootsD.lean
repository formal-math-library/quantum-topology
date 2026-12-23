/-
The simple roots of the orthosymplectic root systems of type `D`.
-/
import Canon.Lemmas.LieSuper.Kac.OrthosymplecticRootsD

/-!
# Simple roots of the root system of `osp(2m | 2n)`

Let `ε_1, …, ε_m`, `m ≥ 2`, and `δ_1, …, δ_n`, `n ≥ 1`, be two orthogonal families of vectors,
orthogonal to each other, of norms `s` and `-s` for a bilinear form.  In the set of the vectors
`± ε_i ± ε_j`, `± δ_k ± δ_l`, `± 2 δ_k` (the even roots) and `± ε_i ± δ_k` (the odd roots) the
family `δ_1 - δ_2, …, δ_(n-1) - δ_n, δ_n - ε_1, ε_1 - ε_2, …, ε_(m-1) - ε_m, ε_(m-1) + ε_m` is a
system of simple roots: its Gram matrix is `s` times `LieSuperalgebraB.gramD`, only the node
`n - 1` is odd, and every root or its opposite is reached from the family.

The two families are put one after the other in a single sequence, to which the statements on
`LieSuperalgebraB.ospEvenRoot` apply.

## Main statements

* `LieSuperalgebraB.exists_isReached_gramD`: the simple roots of type `D`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **Simple roots of type `D`.**  Let `ε` and `δ` be orthogonal families of `m ≥ 2` and `n ≥ 1`
vectors of norms `s` and `-s` for the form `F`, orthogonal to each other, and let the even roots
`D 0` be the vectors `± ε_i ± ε_j`, `± δ_k ± δ_l`, `± 2 δ_k` and the odd roots `D 1` the vectors
`± ε_i ± δ_k`.  Then there is a family of roots with only the node `n - 1` odd, with Gram matrix
`s` times `gramD`, from which every root or its opposite is reached. -/
theorem exists_isReached_gramD (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (F : LinearMap.BilinForm K V) (s : K) (ε : Fin m → V) (δ : Fin n → V)
    (hεε : ∀ i j, F (ε i) (ε j) = if i = j then s else 0)
    (hδδ : ∀ k l, F (δ k) (δ l) = if k = l then -s else 0)
    (hεδ : ∀ i k, F (ε i) (δ k) = 0) (hδε : ∀ k i, F (δ k) (ε i) = 0)
    (D : ZMod 2 → Set V)
    (h0 : ∀ v, v ∈ D 0 ↔ (∃ i j, i ≠ j ∧ (v = ε i + ε j ∨ v = ε i - ε j ∨ v = -ε i - ε j)) ∨
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
      ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k))
    (h1 : ∀ v, v ∈ D 1 ↔
      ∃ i k, v = ε i + δ k ∨ v = ε i - δ k ∨ v = -ε i + δ k ∨ v = -ε i - δ k) :
    ∃ α : Fin (n + m) → V, (∀ i, α i ∈ D (parityAt (n + m) (n - 1) i)) ∧
      (∀ i j, F (α i) (α j) = s * gramD K m n i j) ∧
      ∀ β ∈ D 0 ∪ D 1, IsReached (D 0 ∪ D 1) α β ∨ IsReached (D 0 ∪ D 1) α (-β) := by
  classical
  -- the frame `δ_0, …, δ_(n-1), ε_0, …, ε_(m-1)`
  set u : ℕ → V := fun p =>
    if h : p < n then δ ⟨p, h⟩ else if h' : p - n < m then ε ⟨p - n, h'⟩ else 0 with hu
  have huδ : ∀ p (hp : p < n), u p = δ ⟨p, hp⟩ := fun p hp => by
    simp only [hu, dif_pos hp]
  have huε : ∀ p (hp : ¬p < n) (hp' : p - n < m), u p = ε ⟨p - n, hp'⟩ := fun p hp hp' => by
    simp only [hu, dif_neg hp, dif_pos hp']
  have hF : ∀ p q, p < n + m → q < n + m →
      F (u p) (u q) = if p = q then (if p < n then -s else s) else 0 := by
    intro p q hp hq
    by_cases hpn : p < n <;> by_cases hqn : q < n
    · rw [huδ p hpn, huδ q hqn, hδδ]
      simp only [Fin.mk.injEq, if_pos hpn]
    · rw [huδ p hpn, huε q hqn (by omega), hδε, if_neg (by omega)]
    · rw [huε p hpn (by omega), huδ q hqn, hεδ, if_neg (by omega)]
    · rw [huε p hpn (by omega), huε q hqn (by omega), hεε]
      simp only [Fin.mk.injEq, if_neg hpn]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
  have huδ' : ∀ k : Fin n, δ k = u k.val := fun k => (huδ k.val k.isLt).symm
  have huε' : ∀ i : Fin m, ε i = u (n + i.val) := fun i => by
    rw [huε (n + i.val) (by omega) (by omega)]
    exact congrArg ε (Fin.ext (by simp))
  -- the differences, the sums and the doubles of the members of the frame are roots
  have hsub : ∀ p q, p ≠ q → p < n + m → q < n + m → u p - u q ∈ D 0 ∪ D 1 := by
    intro p q hpq hp hq
    by_cases hpn : p < n <;> by_cases hqn : q < n
    · rw [huδ p hpn, huδ q hqn]
      exact Or.inl ((h0 _).mpr (Or.inr (Or.inl
        ⟨_, _, fun h => hpq (congrArg Fin.val h), Or.inr (Or.inl rfl)⟩)))
    · rw [huδ p hpn, huε q hqn (by omega)]
      exact Or.inr ((h1 _).mpr ⟨_, _, Or.inr (Or.inr (Or.inl (sub_eq_neg_add _ _)))⟩)
    · rw [huε p hpn (by omega), huδ q hqn]
      exact Or.inr ((h1 _).mpr ⟨_, _, Or.inr (Or.inl rfl)⟩)
    · rw [huε p hpn (by omega), huε q hqn (by omega)]
      exact Or.inl ((h0 _).mpr (Or.inl
        ⟨_, _, fun h => hpq (by have := congrArg Fin.val h; simp only at this; omega),
          Or.inr (Or.inl rfl)⟩))
  have hadd : ∀ p q, p ≠ q → p < n + m → q < n + m → u p + u q ∈ D 0 ∪ D 1 := by
    intro p q hpq hp hq
    by_cases hpn : p < n <;> by_cases hqn : q < n
    · rw [huδ p hpn, huδ q hqn]
      exact Or.inl ((h0 _).mpr (Or.inr (Or.inl
        ⟨_, _, fun h => hpq (congrArg Fin.val h), Or.inl rfl⟩)))
    · rw [huδ p hpn, huε q hqn (by omega)]
      exact Or.inr ((h1 _).mpr ⟨_, _, Or.inl (add_comm _ _)⟩)
    · rw [huε p hpn (by omega), huδ q hqn]
      exact Or.inr ((h1 _).mpr ⟨_, _, Or.inl rfl⟩)
    · rw [huε p hpn (by omega), huε q hqn (by omega)]
      exact Or.inl ((h0 _).mpr (Or.inl
        ⟨_, _, fun h => hpq (by have := congrArg Fin.val h; simp only at this; omega),
          Or.inl rfl⟩))
  have htwo : ∀ p, p < n → 2 • u p ∈ D 0 ∪ D 1 := fun p hp => by
    rw [huδ p hp]
    exact Or.inl ((h0 _).mpr (Or.inr (Or.inr
      ⟨_, Or.inl ((two_nsmul _).trans (two_smul K _).symm)⟩)))
  refine ⟨ospEvenRoot u (n + m), fun i => ?_, fun i j => form_ospEvenRoot F hm hF i j,
    fun β hβ => ?_⟩
  · -- the parities
    simp only [parityAt, ospEvenRoot]
    rcases Nat.lt_or_ge (i.val + 1) (n + m) with hi | hi
    · rw [if_pos hi]
      by_cases hin : i.val = n - 1
      · rw [if_pos hin, huδ i.val (by omega), huε (i.val + 1) (by omega) (by omega)]
        exact (h1 _).mpr ⟨_, _, Or.inr (Or.inr (Or.inl (sub_eq_neg_add _ _)))⟩
      · rw [if_neg hin]
        by_cases hi' : i.val + 1 < n
        · rw [huδ i.val (by omega), huδ (i.val + 1) hi']
          exact (h0 _).mpr (Or.inr (Or.inl
            ⟨_, _, fun h => by simpa using congrArg Fin.val h, Or.inr (Or.inl rfl)⟩))
        · rw [huε i.val (by omega) (by omega), huε (i.val + 1) (by omega) (by omega)]
          exact (h0 _).mpr (Or.inl
            ⟨_, _, fun h => by have := congrArg Fin.val h; simp only at this; omega,
              Or.inr (Or.inl rfl)⟩)
    · have hi' := i.isLt
      rw [if_neg (by omega), if_neg (by omega), huε (n + m - 2) (by omega) (by omega),
        huε (n + m - 1) (by omega) (by omega)]
      exact (h0 _).mpr (Or.inl
        ⟨_, _, fun h => by have := congrArg Fin.val h; simp only at this; omega, Or.inl rfl⟩)
  · -- every root or its opposite is reached
    refine isReached_ospEvenRoot_or_neg (n := n) (by omega)
      (fun p q hpq hq => hsub p q (by omega) (by omega) hq)
      (fun p q hpq hq => hadd p q (by omega) (by omega) hq) htwo (fun v hv => ?_) hβ
    -- a difference, a sum or the opposite of a sum of two members of the frame, in order
    have key : ∀ p q, p ≠ q → p < n + m → q < n + m → ∀ v : V,
        v = u p - u q ∨ v = u p + u q ∨ v = -(u p + u q) →
        ∃ i j, i < j ∧ j < n + m ∧
          (v = u i - u j ∨ v = -(u i - u j) ∨ v = u i + u j ∨ v = -(u i + u j)) := by
      intro p q hpq hp hq v hv
      rcases Nat.lt_or_gt_of_ne hpq with h | h
      · rcases hv with rfl | rfl | rfl
        · exact ⟨p, q, h, hq, Or.inl rfl⟩
        · exact ⟨p, q, h, hq, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨p, q, h, hq, Or.inr (Or.inr (Or.inr rfl))⟩
      · rcases hv with rfl | rfl | rfl
        · exact ⟨q, p, h, hp, Or.inr (Or.inl (neg_sub _ _).symm)⟩
        · exact ⟨q, p, h, hp, Or.inr (Or.inr (Or.inl (add_comm _ _)))⟩
        · exact ⟨q, p, h, hp, Or.inr (Or.inr (Or.inr (by rw [add_comm])))⟩
    have hεne : ∀ i j : Fin m, i ≠ j → n + i.val ≠ n + j.val := fun i j hij h =>
      hij (Fin.ext (by omega))
    have hδne : ∀ k l : Fin n, k ≠ l → k.val ≠ l.val := fun k l hkl h => hkl (Fin.ext h)
    rcases hv with hv | hv
    · rcases (h0 v).mp hv with ⟨i, j, hij, rfl | rfl | rfl⟩ | ⟨k, l, hkl, rfl | rfl | rfl⟩ |
        ⟨k, rfl | rfl⟩
      · exact Or.inl (key _ _ (hεne i j hij) (by omega) (by omega) _
          (Or.inr (Or.inl (by rw [huε' i, huε' j]))))
      · exact Or.inl (key _ _ (hεne i j hij) (by omega) (by omega) _
          (Or.inl (by rw [huε' i, huε' j])))
      · exact Or.inl (key _ _ (hεne i j hij) (by omega) (by omega) _
          (Or.inr (Or.inr (by rw [huε' i, huε' j, neg_add']))))
      · exact Or.inl (key _ _ (hδne k l hkl) (by omega) (by omega) _
          (Or.inr (Or.inl (by rw [huδ' k, huδ' l]))))
      · exact Or.inl (key _ _ (hδne k l hkl) (by omega) (by omega) _
          (Or.inl (by rw [huδ' k, huδ' l])))
      · exact Or.inl (key _ _ (hδne k l hkl) (by omega) (by omega) _
          (Or.inr (Or.inr (by rw [huδ' k, huδ' l, neg_add']))))
      · exact Or.inr ⟨k.val, k.isLt, Or.inl (by rw [huδ' k, two_smul, two_nsmul])⟩
      · exact Or.inr ⟨k.val, k.isLt, Or.inr (by rw [huδ' k, two_smul, two_nsmul])⟩
    · obtain ⟨i, k, rfl | rfl | rfl | rfl⟩ := (h1 v).mp hv
      · exact Or.inl (key (n + i.val) k.val (by omega) (by omega) (by omega) _
          (Or.inr (Or.inl (by rw [huε' i, huδ' k]))))
      · exact Or.inl (key (n + i.val) k.val (by omega) (by omega) (by omega) _
          (Or.inl (by rw [huε' i, huδ' k])))
      · exact Or.inl (key k.val (n + i.val) (by omega) (by omega) (by omega) _
          (Or.inl (by rw [huε' i, huδ' k, neg_add_eq_sub])))
      · exact Or.inl (key (n + i.val) k.val (by omega) (by omega) (by omega) _
          (Or.inr (Or.inr (by rw [huε' i, huδ' k, neg_add']))))

end LieSuperalgebraB
