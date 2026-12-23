/-
The sign of a union for all orders of the ends.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ReduceModChar

/-!
# The order of the ends of a union

The sign of a change of the limit at an end depends on the degrees at the ends that come after it.
So signs for two orders of the ends, or for a union and its halves, differ by a function of the
degrees, which this file gives.

## Main definitions and results

* `FurtherProofs.InstantonKnot.laterSum`: the sum of the degrees at the later ends.
* `FurtherProofs.InstantonKnot.exists_quadratic`: the function for two orders of the ends.
* `FurtherProofs.InstantonKnot.exists_unionDegree`: **the function for a union**.
-/

open Function Matrix

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {κ κ' η : Type*} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The sum of the degrees `v` at the ends that lie on the side of `k` and come after it in the
order `r`. -/
def laterSum (ε : κ → ℝ) (r : κ → ℕ) (v : κ → ZMod 2) (k : κ) : ZMod 2 :=
  ∑ᶠ (j) (_ : ε j = ε k ∧ r k < r j), v j

theorem laterSum_eq_sum [Fintype κ] (r : κ → ℕ) (v : κ → ZMod 2) (k : κ) :
    laterSum ε r v k = ∑ j, if ε j = ε k ∧ r k < r j then v j else 0 := by
  simp only [laterSum, finsum_eq_if, finsum_eq_sum_of_fintype]

/-- The sum of the products of the degrees at the pairs of ends whose order is changed. -/
theorem exists_quadratic [Fintype κ] [DecidableEq κ] {r r₁ : κ → ℕ}
    (hr : ∀ i j, ε i = ε j → r i = r j → i = j) (hr₁ : ∀ i j, ε i = ε j → r₁ i = r₁ j → i = j) :
    ∃ Q : (κ → ZMod 2) → ZMod 2, ∀ p k t, Q (update p k t) + Q p + (p k + t) * laterSum ε r p k =
      (p k + t) * laterSum ε r₁ p k := by
  let A : Matrix κ κ (ZMod 2) := .of fun i j => if ε i = ε j ∧ r i < r j ∧ r₁ j < r₁ i then 1 else 0
  refine ⟨fun p => p ⬝ᵥ A *ᵥ p, fun p k t => ?_⟩
  have h1 : update p k t = p + Pi.single k (p k + t) := by
    funext j
    by_cases h : j = k
    · subst h
      rw [update_self, Pi.add_apply, Pi.single_eq_same, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add]
    · rw [update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have h2 : A k k = 0 := if_neg fun h => lt_irrefl _ h.2.1
  have h3 (j : κ) : A k j * p j + p j * A j k + (if ε j = ε k ∧ r k < r j then p j else 0) =
      if ε j = ε k ∧ r₁ k < r₁ j then p j else 0 := by
    by_cases hε : ε j = ε k
    · by_cases hj : j = k
      · simp [hj, h2]
      · rcases lt_or_gt_of_ne fun h => hj (hr j k hε h) with h | h <;>
          rcases lt_or_gt_of_ne fun h => hj (hr₁ j k hε h) with h' | h' <;>
            simp [A, hε, h, h', h.not_gt, h'.not_gt, CharTwo.add_self_eq_zero]
    · simp [A, hε, Ne.symm hε]
  rw [h1, laterSum_eq_sum, laterSum_eq_sum, ← Finset.sum_congr rfl fun j _ => h3 j]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    Finset.sum_add_distrib, mul_add]
  have h4 (u : ZMod 2) : p ⬝ᵥ A *ᵥ Pi.single k u = u * ∑ x, p x * A x k := by
    rw [Matrix.mulVec_single, dotProduct_smul]
    exact mul_comm _ _
  have h5 (u : ZMod 2) : (A *ᵥ Pi.single k u) k = 0 := by
    rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, h2, smul_zero]
  rw [h4, h5]
  change _ + (p k + t) * ∑ x, A k x * p x + _ + _ + _ = _
  linear_combination CharTwo.add_self_eq_zero (p ⬝ᵥ A *ᵥ p)

section Sum

variable [Fintype κ] [Fintype κ'] (r : κ ⊕ κ' → ℕ) (a : κ → ZMod 2) (b : κ' → ZMod 2)

theorem laterSum_inl (k : κ) : laterSum (Sum.elim ε ε') r (Sum.elim a b) (.inl k) =
    laterSum ε (r ∘ .inl) a k + ∑ j, if ε' j = ε k ∧ r (.inl k) < r (.inr j) then b j else 0 := by
  rw [laterSum_eq_sum, laterSum_eq_sum, Fintype.sum_sum_type]
  rfl

theorem laterSum_inr (k : κ') : laterSum (Sum.elim ε ε') r (Sum.elim a b) (.inr k) =
    (∑ j, if ε j = ε' k ∧ r (.inr k) < r (.inl j) then a j else 0) +
      laterSum ε' (r ∘ .inr) b k := by
  rw [laterSum_eq_sum, laterSum_eq_sum, Fintype.sum_sum_type]
  rfl

end Sum

/-- **The sign of a union.**  The joined ends `η` come last on both halves.  The signs of changes
of the limits on the halves and on the union differ by those of a function of the degrees `a`, `b`
at the other ends and of the sum of the degrees at the joined ends. -/
theorem exists_unionDegree [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) (hε' : ∀ k, ε' k = 1 ∨ ε' k = -1) {r₁ : η ⊕ κ → ℕ}
    {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
    (h₁ : ∀ j k, ε j = ε k → r₁ (.inr j) = r₁ (.inr k) → j = k)
    (h₂ : ∀ j k, ε' j = ε' k → r₂ (.inr j) = r₂ (.inr k) → j = k)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → r j = r k → j = k)
    (hη : ∀ j k, r₁ (.inl j) < r₁ (.inl k) ↔ r₂ (.inl j) < r₂ (.inl k))
    (hl₁ : ∀ k, ε k = 1 → ∀ j, r₁ (.inr k) < r₁ (.inl j))
    (hl₂ : ∀ k, ε' k = -1 → ∀ j, r₂ (.inr k) < r₂ (.inl j)) (c₁ c₂ : ZMod 2) :
    ∃ Q : (κ → ZMod 2) → (κ' → ZMod 2) → ZMod 2 → ZMod 2,
      ∀ (v : η → ZMod 2) (a : κ → ZMod 2) (b : κ' → ZMod 2) (u : ZMod 2),
      (∀ k, Q a b (∑ j, v j + u) + Q a b (∑ j, v j) = u *
        (laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim v a) (.inl k) +
          laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim v b) (.inl k) +
          (c₁ + ∑ j, v j + ∑ j, a j) + (c₂ + ∑ j, v j + ∑ j, b j) + u)) ∧
      (∀ k, Q (update a k (a k + u)) b (∑ j, v j) + Q a b (∑ j, v j) = u *
        (laterSum (Sum.elim ε ε') r (Sum.elim a b) (.inl k) +
          laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim v a) (.inr k) +
          if ε k = 1 then 0 else c₂ + ∑ j, v j + ∑ j, b j)) ∧
      ∀ k, Q a (update b k (b k + u)) (∑ j, v j) + Q a b (∑ j, v j) = u *
        (laterSum (Sum.elim ε ε') r (Sum.elim a b) (.inr k) +
          laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim v b) (.inr k) +
          if ε' k = 1 then c₁ + ∑ j, v j + ∑ j, a j else 0) := by
  obtain ⟨q₁, hq₁⟩ := exists_quadratic (ε := ε) (r := r ∘ .inl) (r₁ := r₁ ∘ .inr)
    (fun i j h h' => Sum.inl_injective (hr _ _ h h')) h₁
  obtain ⟨q₂, hq₂⟩ := exists_quadratic (ε := ε') (r := r ∘ .inr) (r₁ := r₂ ∘ .inr)
    (fun i j h h' => Sum.inr_injective (hr _ _ h h')) h₂
  let M : Matrix κ κ' (ZMod 2) := .of fun k j =>
    (if ε' j = ε k ∧ r (.inl k) < r (.inr j) then 1 else 0) + if ε k = 1 then 0 else 1
  have hM (k : κ) (j : κ') : M k j =
      (if ε k = ε' j ∧ r (.inr j) < r (.inl k) then 1 else 0) + if ε' j = 1 then 1 else 0 := by
    by_cases h : ε k = ε' j
    · rcases lt_or_gt_of_ne fun h' => Sum.inl_ne_inr (hr (.inl k) (.inr j) h h') with h' | h' <;>
        by_cases hj : ε' j = 1 <;> simp [M, h, hj, h', h'.not_gt, CharTwo.add_self_eq_zero]
    · have h1 : (if ε k = 1 then 0 else 1 : ZMod 2) = if ε' j = 1 then 1 else 0 := by
        rcases hε k with hk | hk <;> rcases hε' j with hj | hj <;> norm_num [hk, hj] <;>
          exact h (hk.trans hj.symm)
      simp only [M, of_apply, h, Ne.symm h, false_and, if_false, zero_add, h1]
  let i₁ : κ → ZMod 2 := fun k => if ε k = 1 then 0 else c₂
  let i₂ : κ' → ZMod 2 := fun k => if ε' k = 1 then c₁ else 0
  refine ⟨fun a b D => D * (1 + c₁ + c₂ + ∑ j, a j + ∑ j, b j) + q₁ a + q₂ b + a ⬝ᵥ M *ᵥ b +
    a ⬝ᵥ i₁ + b ⬝ᵥ i₂, fun v a b u => ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩⟩
  · have h5 : laterSum (Sum.elim (fun _ => 1) ε) r₁ (Sum.elim v a) (.inl k) =
        laterSum (Sum.elim (fun _ => -1) ε') r₂ (Sum.elim v b) (.inl k) := by
      rw [laterSum_inl, laterSum_inl, laterSum_eq_sum, laterSum_eq_sum,
        Finset.sum_eq_zero fun j _ => if_neg fun h => (hl₁ j h.1 k).not_gt h.2,
        Finset.sum_eq_zero fun j _ => if_neg fun h => (hl₂ j h.1 k).not_gt h.2]
      simp [hη]
    have h6 : u * u = u := by fin_cases u <;> rfl
    rw [h5]
    linear_combination (norm := (ring_nf; reduce_mod_char)) -h6
  · have h5 := hq₁ a k (a k + u)
    have h6 : (M *ᵥ b) k = (∑ j, if ε' j = ε k ∧ r (.inl k) < r (.inr j) then b j else 0) +
        if ε k = 1 then 0 else ∑ j, b j := by
      simp [Matrix.mulVec, dotProduct, M, add_mul, Finset.sum_add_distrib]
    have h7 : (∑ j, if 1 = ε k ∧ r₁ (.inr k) < r₁ (.inl j) then v j else 0) =
        if ε k = 1 then ∑ j, v j else 0 := by
      by_cases hk : ε k = 1
      · simp [hk, hl₁ k hk]
      · simp [hk, Ne.symm hk]
    rw [laterSum_inl, laterSum_inr, h7]
    rw [Pi.update_eq_sub_add_single] at h5 ⊢
    simp only [add_dotProduct, sub_dotProduct, single_dotProduct, h6, Pi.add_apply, Pi.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, i₁]
    split_ifs <;> linear_combination (norm := (ring_nf; reduce_mod_char)) h5
  · have h5 := hq₂ b k (b k + u)
    have h6 : (a ᵥ* M) k = (∑ j, if ε j = ε' k ∧ r (.inr k) < r (.inl j) then a j else 0) +
        if ε' k = 1 then ∑ j, a j else 0 := by
      simp [Matrix.vecMul, dotProduct, hM, mul_add, Finset.sum_add_distrib]
    have h7 : (∑ j, if -1 = ε' k ∧ r₂ (.inr k) < r₂ (.inl j) then v j else 0) =
        if ε' k = 1 then 0 else ∑ j, v j := by
      rcases hε' k with hk | hk
      · norm_num [hk]
      · norm_num [hk, hl₂ k hk]
    rw [laterSum_inr, laterSum_inr, h7]
    rw [Pi.update_eq_sub_add_single] at h5 ⊢
    simp only [dotProduct_mulVec, dotProduct_add, dotProduct_sub, dotProduct_single, add_dotProduct,
      sub_dotProduct, single_dotProduct, h6, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true, i₂]
    split_ifs <;> linear_combination (norm := (ring_nf; reduce_mod_char)) h5

end FurtherProofs.InstantonKnot
