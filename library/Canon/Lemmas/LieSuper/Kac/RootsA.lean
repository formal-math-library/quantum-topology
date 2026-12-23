/-
The simple roots of the special linear root systems.
-/
import Canon.Lemmas.LieSuper.Kac.RootsB

/-!
# Simple roots of the root system of `sl(a + 1 | b + 1)`

The odd roots of `sl(a + 1 | b + 1)` are the vectors `± (ε_i - δ_k)`; here they are given as a
grid `γ i k` of vectors with `γ i k + γ j l = γ i l + γ j k`, so that the differences
`γ i k - γ j k` (the roots `ε_i - ε_j`) and `γ i k - γ i l` (the roots `δ_l - δ_k`) do not depend
on `k` and on `i`; no vectors `ε_i`, `δ_k` are asked for.  For a bilinear form with
`(γ i k, γ j l) = s (δ_ij - δ_kl)` the family `γ 0 0 - γ 1 0, …, γ (a-1) 0 - γ a 0`, `γ a 0`,
`γ a 1 - γ a 0, …, γ a b - γ a (b-1)` is a system of simple roots: its Gram matrix is `s` times
`LieSuperalgebraB.gramA`, only the node `a` is odd, and every root or its opposite is reached
from the family.

## Main statements

* `LieSuperalgebraB.exists_isReached_gramA`: the simple roots of type `A`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The entries of `gramA` are the second differences of the diagonal matrix of the signs `1`
(up to the place `a`) and `-1` (after it). -/
private theorem gramA_eq_sub (a b : ℕ) (i j : Fin (a + b + 1)) :
    gramA K a b i j =
      (if i.val = j.val then (if i.val ≤ a then 1 else -1) else 0) -
        (if i.val = j.val + 1 then (if i.val ≤ a then 1 else -1) else 0) -
        (if i.val + 1 = j.val then (if i.val + 1 ≤ a then 1 else -1) else 0) +
        (if i.val + 1 = j.val + 1 then (if i.val + 1 ≤ a then 1 else -1) else 0) := by
  simp only [gramA, chainGram, Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

/-- **Simple roots of type `A`.**  Let `γ` be a grid of vectors with
`γ i k + γ j l = γ i l + γ j k` and `F (γ i k) (γ j l) = s (δ_ij - δ_kl)`, let the even roots
`D 0` be the differences `γ i k - γ j k`, `i ≠ j`, and `γ i k - γ i l`, `k ≠ l`, and the odd
roots `D 1` the vectors `± γ i k`.  Then there is a family of roots with only the node `a` odd,
with Gram matrix `s` times `gramA`, from which every root or its opposite is reached. -/
theorem exists_isReached_gramA (a b : ℕ) (F : LinearMap.BilinForm K V) (s : K)
    (γ : Fin (a + 1) → Fin (b + 1) → V) (hγ : ∀ i j k l, γ i k + γ j l = γ i l + γ j k)
    (hF : ∀ i j k l, F (γ i k) (γ j l) =
      s * ((if i = j then 1 else 0) - (if k = l then 1 else 0)))
    (D : ZMod 2 → Set V)
    (h0 : ∀ v, v ∈ D 0 ↔ (∃ i j k, i ≠ j ∧ v = γ i k - γ j k) ∨
      (∃ i k l, k ≠ l ∧ v = γ i k - γ i l))
    (h1 : ∀ v, v ∈ D 1 ↔ ∃ i k, v = γ i k ∨ v = -γ i k) :
    ∃ α : Fin (a + b + 1) → V, (∀ i, α i ∈ D (parityAt (a + b + 1) a i)) ∧
      (∀ i j, F (α i) (α j) = s * gramA K a b i j) ∧
      ∀ β ∈ D 0 ∪ D 1, IsReached (D 0 ∪ D 1) α β ∨ IsReached (D 0 ∪ D 1) α (-β) := by
  -- the grid is determined by its first row and its first column
  have hA : ∀ i k, γ i k = γ i 0 - γ 0 0 + γ 0 k := fun i k =>
    (eq_sub_of_add_eq (hγ i 0 k 0)).trans (by abel)
  -- the frame `ε_0 - δ_0, …, ε_a - δ_0, δ_0 - δ_0, …, δ_b - δ_0`
  obtain ⟨u, hu1, hu2⟩ : ∃ u : ℕ → V, (∀ i : Fin (a + 1), u i = γ i 0) ∧
      ∀ k : Fin (b + 1), u (a + 1 + k) = γ 0 0 - γ 0 k := by
    refine ⟨fun p => if h : p < a + 1 then γ ⟨p, h⟩ 0
      else if h' : p - (a + 1) < b + 1 then γ 0 0 - γ 0 ⟨p - (a + 1), h'⟩ else 0,
      fun i => ?_, fun k => ?_⟩
    · exact dif_pos i.isLt
    · have h : ¬ (a + 1 + k.val < a + 1) := by omega
      have h' : a + 1 + k.val - (a + 1) < b + 1 := by
        have := k.isLt
        omega
      have hk : (⟨a + 1 + k.val - (a + 1), h'⟩ : Fin (b + 1)) = k := Fin.ext (by simp)
      simp only [dif_neg h, dif_pos h', hk]
  have hcase : ∀ p, p ≤ a + b + 1 →
      (∃ i : Fin (a + 1), p = i.val) ∨ ∃ k : Fin (b + 1), p = a + 1 + k.val := by
    intro p hp
    by_cases h : p < a + 1
    · exact Or.inl ⟨⟨p, h⟩, rfl⟩
    · exact Or.inr ⟨⟨p - (a + 1), by omega⟩, by simp only; omega⟩
  -- the roots in the frame
  have hM0 : ∀ p q, p ≠ q → p ≤ a + b + 1 → q ≤ a + b + 1 → (p ≤ a ↔ q ≤ a) →
      u p - u q ∈ D 0 := by
    intro p q hpq hp hq hiff
    rcases hcase p hp with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> rcases hcase q hq with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · rw [hu1, hu1]
      exact (h0 _).mpr (Or.inl ⟨i, j, 0, fun h => hpq (by rw [h]), rfl⟩)
    · have := i.isLt
      omega
    · have := j.isLt
      omega
    · rw [hu2, hu2]
      exact (h0 _).mpr (Or.inr ⟨0, l, k, fun h => hpq (by rw [h]), by abel⟩)
  have hM1 : ∀ p q, p ≤ a + b + 1 → q ≤ a + b + 1 → ¬ (p ≤ a ↔ q ≤ a) → u p - u q ∈ D 1 := by
    intro p q hp hq hiff
    rcases hcase p hp with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> rcases hcase q hq with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · have := i.isLt
      have := j.isLt
      omega
    · rw [hu1, hu2]
      exact (h1 _).mpr ⟨i, l, Or.inl (by rw [hA i l]; abel)⟩
    · rw [hu2, hu1]
      exact (h1 _).mpr ⟨j, k, Or.inr (by rw [hA j k]; abel)⟩
    · omega
  have hM : ∀ p q, p ≠ q → p ≤ a + b + 1 → q ≤ a + b + 1 → u p - u q ∈ D 0 ∪ D 1 := by
    intro p q hpq hp hq
    by_cases hiff : p ≤ a ↔ q ≤ a
    · exact Or.inl (hM0 p q hpq hp hq hiff)
    · exact Or.inr (hM1 p q hp hq hiff)
  have hrep : ∀ β ∈ D 0 ∪ D 1, ∃ p q, p ≠ q ∧ p ≤ a + b + 1 ∧ q ≤ a + b + 1 ∧
      β = u p - u q := by
    rintro β (hβ | hβ)
    · rcases (h0 β).mp hβ with ⟨i, j, k, hij, rfl⟩ | ⟨i, k, l, hkl, rfl⟩
      · have := i.isLt
        have := j.isLt
        refine ⟨i, j, fun h => hij (Fin.ext h), by omega, by omega, ?_⟩
        rw [hu1, hu1, hA i k, hA j k]
        abel
      · have := k.isLt
        have := l.isLt
        refine ⟨a + 1 + l, a + 1 + k, fun h => hkl (Fin.ext (by omega)), by omega, by omega, ?_⟩
        rw [hu2, hu2, hA i k, hA i l]
        abel
    · obtain ⟨i, k, rfl | rfl⟩ := (h1 β).mp hβ
      · have := i.isLt
        have := k.isLt
        refine ⟨i, a + 1 + k, by omega, by omega, by omega, ?_⟩
        rw [hu1, hu2, hA i k]
        abel
      · have := i.isLt
        have := k.isLt
        refine ⟨a + 1 + k, i, by omega, by omega, by omega, ?_⟩
        rw [hu1, hu2, hA i k]
        abel
  -- the form in the frame
  have hG : ∀ p q, p ≤ a + b + 1 → q ≤ a + b + 1 → F (u p) (u q) =
      s * ((if p = q then (if p ≤ a then 1 else -1) else 0) - 1 +
        (if p = a + 1 then 1 else 0) + (if q = a + 1 then 1 else 0)) := by
    intro p q hp hq
    rcases hcase p hp with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> rcases hcase q hq with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · have := i.isLt
      have := j.isLt
      rw [hu1, hu1, hF]
      simp only [Fin.ext_iff, if_true]
      split_ifs <;> first | omega | ring1
    · have := i.isLt
      rw [hu1, hu2]
      simp only [map_sub, hF, Fin.ext_iff, Fin.val_zero, if_true]
      split_ifs <;> first | omega | ring1
    · have := j.isLt
      rw [hu2, hu1]
      simp only [map_sub, LinearMap.sub_apply, hF, Fin.ext_iff, Fin.val_zero, if_true]
      split_ifs <;> first | omega | ring1
    · rw [hu2, hu2]
      simp only [map_sub, LinearMap.sub_apply, hF, Fin.ext_iff, Fin.val_zero, if_true]
      split_ifs <;> first | omega | ring1
  refine ⟨fun i => u i - u (i + 1), fun i => ?_, fun i j => ?_, fun β hβ => ?_⟩
  · have hi := i.isLt
    by_cases hia : i.val = a
    · have hp : parityAt (a + b + 1) a i = 1 := if_pos hia
      rw [hp]
      exact hM1 i (i + 1) (by omega) (by omega) (by omega)
    · have hp : parityAt (a + b + 1) a i = 0 := if_neg hia
      rw [hp]
      exact hM0 i (i + 1) (by omega) (by omega) (by omega) (by omega)
  · have hi := i.isLt
    have hj := j.isLt
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      hG i j (by omega) (by omega), hG i (j + 1) (by omega) (by omega),
      hG (i + 1) j (by omega) (by omega), hG (i + 1) (j + 1) (by omega) (by omega),
      gramA_eq_sub]
    ring
  · obtain ⟨p, q, hpq, hp, hq, rfl⟩ := hrep β hβ
    have hsub : ∀ p q, p < q → q ≤ a + b + 1 → u p - u q ∈ D 0 ∪ D 1 :=
      fun p q hpq hq => hM p q (by omega) (by omega) hq
    rcases lt_or_gt_of_ne hpq with h | h
    · exact Or.inl (isReached_sub_of_lt u hsub h hq)
    · refine Or.inr ?_
      rw [neg_sub]
      exact isReached_sub_of_lt u hsub h hp

end LieSuperalgebraB
