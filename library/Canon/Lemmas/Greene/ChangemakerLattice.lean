/-
Irreducibility of the standard vectors of a changemaker lattice.
-/
import Canon.Lemmas.Greene.Changemaker
import Canon.Lemmas.Greene.Lattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Changemaker lattices

The orthogonal complement of a changemaker with the restricted dot product, and the lemmas of
Greene 3.4 on irreducible and unbreakable vectors in it.

## Main results

* `Greene.IsChangemaker.not_isReducible_standard`: standard vectors are irreducible.
* `Greene.IsChangemaker.not_isBreakable_standard`: standard vectors that are not tight are
  unbreakable.
* `Greene.IsChangemaker.not_isReducible_tight_sub_tight`,
  `Greene.IsChangemaker.not_isReducible_add_tight`,
  `Greene.IsChangemaker.not_isReducible_succ_sub_tight`: three further irreducible vectors
  attached to a tight index.
-/

open Finset
open LinearMap (BilinForm)

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- The integer vectors orthogonal to `σ`. -/
def perp (σ : Fin (n + 1) → ℤ) : Submodule ℤ (Fin (n + 1) → ℤ) :=
  LinearMap.ker ((dotProductBilin ℤ ℤ).flip σ)

/-- The dot product on the vectors orthogonal to `σ`. -/
def perpForm (σ : Fin (n + 1) → ℤ) : BilinForm ℤ (perp σ) :=
  LinearMap.BilinForm.restrict (dotProductBilin ℤ ℤ) (perp σ)

/-- Membership in the orthogonal complement. -/
theorem mem_perp {v : Fin (n + 1) → ℤ} : v ∈ perp σ ↔ v ⬝ᵥ σ = 0 := Iff.rfl

/-- The pairing of the orthogonal complement is the dot product. -/
theorem perpForm_apply (x y : perp σ) :
    perpForm σ x y = (x : Fin (n + 1) → ℤ) ⬝ᵥ y := rfl

/-- The standard vector of index `j ≠ 0` as a vector of the changemaker lattice. -/
def IsChangemaker.standard (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) : perp σ :=
  ⟨standardVector σ j, h.standardVector_dotProduct hj⟩

/-- To prove that a vector of the lattice is irreducible it suffices to refute all decompositions
in the ambient coordinates. -/
theorem not_isReducible_of_forall {v : perp σ}
    (h : ∀ x y : Fin (n + 1) → ℤ, x ⬝ᵥ σ = 0 → y ⬝ᵥ σ = 0 → x ≠ 0 → y ≠ 0 →
      x + y = v → ¬ 0 ≤ x ⬝ᵥ y) : ¬ IsReducible (perpForm σ) v := by
  rintro ⟨x, y, hx, hy, hxy, hB⟩
  exact h x y x.2 y.2 (by simpa using hx) (by simpa using hy) (by rw [← hxy]; rfl) hB

/-- Two integers whose sum has absolute value at most `1` have a product `≤ 0`. -/
private theorem mul_nonpos_of_add {a b v : ℤ} (h : a + b = v) (h1 : -1 ≤ v) (h2 : v ≤ 1) :
    a * b ≤ 0 := by
  rcases le_total a 0 with ha | ha
  · rcases ha.eq_or_lt with ha | ha
    · simp [ha]
    · exact mul_nonpos_of_nonpos_of_nonneg ha.le (by omega)
  · rcases ha.eq_or_lt with ha | ha
    · simp [← ha]
    · exact mul_nonpos_of_nonneg_of_nonpos ha.le (by omega)

/-- Two integers with product zero split their sum trivially. -/
private theorem eq_zero_and_eq_of_mul {a b v : ℤ} (h : a + b = v) (h0 : a * b = 0) :
    (a = 0 ∧ b = v) ∨ (a = v ∧ b = 0) := by
  rcases mul_eq_zero.1 h0 with h' | h' <;> omega

/-- A decomposition with non-negative pairing of a vector whose entries are at most `1` in
absolute value, except for one entry `2`, is orthogonal coordinatewise, or splits the `2` evenly
and has at most one further coordinate, with product `-1`, where both parts are nonzero. -/
private theorem decompose_two {x y v : Fin (n + 1) → ℤ} (hxy : x + y = v) (hB : 0 ≤ x ⬝ᵥ y)
    {a : Fin (n + 1)} (ha : v a = 2) (h : ∀ i, i ≠ a → -1 ≤ v i ∧ v i ≤ 1) :
    (∀ i, x i * y i = 0) ∨ ((x a = 1 ∧ y a = 1) ∧ ((∀ i, i ≠ a → x i * y i = 0) ∨
      ∃ k, k ≠ a ∧ x k * y k = -1 ∧ ∀ i, i ≠ a → i ≠ k → x i * y i = 0)) := by
  have hadd : ∀ i, x i + y i = v i := fun i => congrFun hxy i
  have hle : ∀ i ∈ univ.erase a, x i * y i ≤ 0 := fun i hi =>
    mul_nonpos_of_add (hadd i) (h i (ne_of_mem_erase hi)).1 (h i (ne_of_mem_erase hi)).2
  have hsum : x ⬝ᵥ y = x a * y a + ∑ i ∈ univ.erase a, x i * y i :=
    (add_sum_erase _ _ (mem_univ a)).symm
  have ha1 : x a * y a ≤ 1 := by
    have := hadd a
    nlinarith [sq_nonneg (x a - y a)]
  have hnp := Finset.sum_nonpos hle
  by_cases h0 : x a * y a ≤ 0
  · left
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (by linarith)
    intro i
    by_cases hi : i = a
    · subst hi; linarith
    · exact hz i (mem_erase.2 ⟨hi, mem_univ i⟩)
  · right
    have hone : x a * y a = 1 := by omega
    refine ⟨?_, ?_⟩
    · have := hadd a
      have hsq : (x a - 1) * (x a - 1) = 0 := by
        rw [ha] at this
        linear_combination x a * this - hone
      have := mul_self_eq_zero.1 hsq
      omega
    by_cases hall : ∀ i, i ≠ a → x i * y i = 0
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨k, hka, hk⟩ := hall
      have hkm : k ∈ univ.erase a := mem_erase.2 ⟨hka, mem_univ k⟩
      rw [← add_sum_erase _ _ hkm] at hsum
      have hle' : ∀ i ∈ (univ.erase a).erase k, x i * y i ≤ 0 := fun i hi =>
        hle i (mem_of_mem_erase hi)
      have hk0 := hle k hkm
      have hnp' := Finset.sum_nonpos hle'
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hle').1 (by omega)
      exact Or.inr ⟨k, hka, by omega,
        fun i hi hik => hz i (mem_erase.2 ⟨hik, mem_erase.2 ⟨hi, mem_univ i⟩⟩)⟩

namespace IsChangemaker

/-- A non-negative vector orthogonal to a changemaker vanishes. -/
theorem eq_zero_of_nonneg (h : IsChangemaker σ) {z : Fin (n + 1) → ℤ} (hz : z ⬝ᵥ σ = 0)
    (hnn : ∀ i, 0 ≤ z i) : z = 0 := funext fun i =>
  (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (hnn x) (h.pos x).le).1 hz i
    (mem_univ i))).resolve_right (h.pos i).ne'

/-- A vector with a single negative entry `-1` splits only trivially into two orthogonal vectors
with disjoint supports. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero (h : IsChangemaker σ) {x y v : Fin (n + 1) → ℤ}
    (hx : x ⬝ᵥ σ = 0) (hy : y ⬝ᵥ σ = 0) (hxy : x + y = v) {j : Fin (n + 1)}
    (hnn : ∀ i, i ≠ j → 0 ≤ v i) (hzero : ∀ i, x i * y i = 0) : x = 0 ∨ y = 0 := by
  have hadd : ∀ i, x i + y i = v i := fun i => congrFun hxy i
  have key : ∀ i, i ≠ j → 0 ≤ x i ∧ 0 ≤ y i := fun i hi => by
    have := hnn i hi
    rcases eq_zero_and_eq_of_mul (hadd i) (hzero i) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
  rcases mul_eq_zero.1 (hzero j) with e | e
  · exact Or.inl (h.eq_zero_of_nonneg hx fun i => if hi : i = j then by simp [hi, e] else
      (key i hi).1)
  · exact Or.inr (h.eq_zero_of_nonneg hy fun i => if hi : i = j then by simp [hi, e] else
      (key i hi).2)

/-- A reducible vector with one entry `2`, one entry `-1` at `j` and the others `0` or `1` has an
orthogonal part `z` that is `1` where the vector is `2`, `-1` at some `k < j` where the vector
vanishes, and elsewhere between `0` and the vector. -/
theorem exists_part_of_reducible (h : IsChangemaker σ) {x y v : Fin (n + 1) → ℤ}
    (hx : x ⬝ᵥ σ = 0) (hy : y ⬝ᵥ σ = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x + y = v)
    (hB : 0 ≤ x ⬝ᵥ y) {a j : Fin (n + 1)} (ha : v a = 2) (hj : v j = -1)
    (hv : ∀ i, i ≠ a → i ≠ j → 0 ≤ v i ∧ v i ≤ 1) :
    ∃ (z : Fin (n + 1) → ℤ) (k : Fin (n + 1)), z ⬝ᵥ σ = 0 ∧ k < j ∧ k ≠ a ∧ v k = 0 ∧
      z k = -1 ∧ z a = 1 ∧ z j = 0 ∧
      ∀ i, i ≠ k → i ≠ a → i ≠ j → 0 ≤ z i ∧ z i ≤ v i := by
  have haj : a ≠ j := fun e => by rw [e, hj] at ha; omega
  have hbd : ∀ i, i ≠ a → -1 ≤ v i ∧ v i ≤ 1 := fun i hi => by
    by_cases hij : i = j
    · subst hij; omega
    · have := hv i hi hij; omega
  have hnn : ∀ i, i ≠ j → 0 ≤ v i := fun i hi => by
    by_cases hia : i = a
    · subst hia; omega
    · exact (hv i hia hi).1
  rcases decompose_two hxy hB ha hbd with hz | ⟨⟨hxa, hya⟩, hz | ⟨k, hka, hk, hz⟩⟩
  · exact ((h.eq_zero_or_eq_zero_of_mul_eq_zero hx hy hxy hnn hz).elim hx0 hy0).elim
  · exfalso
    rcases mul_eq_zero.1 (hz j haj.symm) with e | e
    · refine hx0 (h.eq_zero_of_nonneg hx fun i => ?_)
      by_cases hia : i = a
      · subst hia; omega
      by_cases hij : i = j
      · subst hij; omega
      rcases eq_zero_and_eq_of_mul (congrFun hxy i) (hz i hia) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · omega
      · rw [e1]; exact hnn i hij
    · refine hy0 (h.eq_zero_of_nonneg hy fun i => ?_)
      by_cases hia : i = a
      · subst hia; omega
      by_cases hij : i = j
      · subst hij; omega
      rcases eq_zero_and_eq_of_mul (congrFun hxy i) (hz i hia) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e2]; exact hnn i hij
      · omega
  · -- the coordinate `k` is `1` on one part and `-1` on the other
    wlog hxk : x k = 1 generalizing x y with key
    · have hyk : y k = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hk with e | e
        · exact absurd e hxk
        · rw [e] at hk; omega
      exact key hy hx hy0 hx0 ((add_comm y x).trans hxy) (by rwa [dotProduct_comm]) hya hxa
        (by rwa [mul_comm]) (fun i h1 h2 => by rw [mul_comm]; exact hz i h1 h2) hyk
    have hyk : y k = -1 := by rw [hxk, one_mul] at hk; exact hk
    have hvk : v k = 0 := by
      have := congrFun hxy k
      simp only [Pi.add_apply] at this
      omega
    have hkj : k ≠ j := fun e => by rw [e, hj] at hvk; omega
    have hparts : ∀ i, i ≠ a → i ≠ k →
        (x i = 0 ∧ y i = v i) ∨ (x i = v i ∧ y i = 0) := fun i h1 h2 =>
      eq_zero_and_eq_of_mul (congrFun hxy i) (hz i h1 h2)
    have hxj : x j = -1 ∧ y j = 0 := by
      rcases hparts j haj.symm hkj.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine absurd (h.eq_zero_of_nonneg hx fun i => ?_) hx0
        by_cases hia : i = a
        · subst hia; omega
        by_cases hik : i = k
        · subst hik; omega
        by_cases hij : i = j
        · subst hij; omega
        rcases hparts i hia hik with ⟨e3, e4⟩ | ⟨e3, e4⟩
        · omega
        · rw [e3]; exact hnn i hij
      · omega
    have hxnn : ∀ i, i ≠ j → 0 ≤ x i := fun i hij => by
      by_cases hia : i = a
      · subst hia; omega
      by_cases hik : i = k
      · subst hik; omega
      rcases hparts i hia hik with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · omega
      · rw [e3]; exact hnn i hij
    refine ⟨y, k, hy, ?_, hka, hvk, hyk, hya, hxj.2, fun i hik hia hij => ?_⟩
    · by_contra hlt
      have hlt' : j < k := (not_lt.1 hlt).lt_of_ne hkj.symm
      have h2 := h.dotProduct_self_eq_two_of_pos_of_gt hx hxj.1 hxnn hlt' (by omega)
      have h3 : ∑ i ∈ ({a, j, k} : Finset (Fin (n + 1))), x i * x i ≤ x ⬝ᵥ x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_self_nonneg _
      rw [sum_insert (by simp [haj, hka.symm]), sum_pair hkj.symm, hxa, hxj.1, hxk, h2] at h3
      omega
    · have := hnn i hij
      rcases hparts i hia hik with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> omega

/-- A vector of the lattice with entries `0` or `1` apart from a single `-1` is irreducible. -/
theorem not_isReducible_of_le_one (h : IsChangemaker σ) {v : perp σ} {j : Fin (n + 1)}
    (hj : (v : Fin (n + 1) → ℤ) j = -1)
    (hv : ∀ i, i ≠ j → 0 ≤ (v : Fin (n + 1) → ℤ) i ∧ (v : Fin (n + 1) → ℤ) i ≤ 1) :
    ¬ IsReducible (perpForm σ) v := by
  refine not_isReducible_of_forall fun x y hx hy hx0 hy0 hxy hB => ?_
  have hle : ∀ i ∈ univ, x i * y i ≤ 0 := fun i _ => by
    by_cases hi : i = j
    · exact mul_nonpos_of_add (congrFun hxy i) (by rw [hi, hj]) (by rw [hi, hj]; norm_num)
    · exact mul_nonpos_of_add (congrFun hxy i) (by linarith [(hv i hi).1]) (hv i hi).2
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (le_antisymm (Finset.sum_nonpos hle) hB)
  exact (h.eq_zero_or_eq_zero_of_mul_eq_zero hx hy hxy (fun i hi => (hv i hi).1)
    fun i => hz i (mem_univ i)).elim hx0 hy0

/-- Standard vectors are irreducible. -/
theorem not_isReducible_standard (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0) :
    ¬ IsReducible (perpForm σ) (h.standard hj) := by
  by_cases ht : IsTightAt σ j
  · refine not_isReducible_of_forall fun x y hx hy hx0 hy0 hxy hB => ?_
    change x + y = standardVector σ j at hxy
    have hv : ∀ i, i ≠ 0 → i ≠ j → 0 ≤ standardVector σ j i ∧ standardVector σ j i ≤ 1 :=
      fun i h0 hi => ⟨standardVector_nonneg hi, standardVector_le_one (Or.inr h0)⟩
    obtain ⟨z, k, -, hkj, hk0, hvk, -⟩ := h.exists_part_of_reducible hx hy hx0 hy0 hxy hB
      (a := 0) (by simp [standardVector_of_isTightAt ht, hj.symm]) (standardVector_self σ j) hv
    simp [standardVector_of_isTightAt ht, hkj.ne, hk0, hkj] at hvk
  · exact h.not_isReducible_of_le_one (standardVector_self σ j) fun i hi =>
      ⟨standardVector_nonneg hi, standardVector_le_one (Or.inl ht)⟩

/-- Standard vectors that are not tight are unbreakable. -/
theorem not_isBreakable_standard (h : IsChangemaker σ) {j : Fin (n + 1)} (hj : j ≠ 0)
    (ht : ¬ IsTightAt σ j) : ¬ IsBreakable (perpForm σ) (h.standard hj) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hx3, hy3, hB⟩
  replace hxy : x + y = standardVector σ j := congrArg Subtype.val hxy
  change 3 ≤ x ⬝ᵥ x at hx3
  change 3 ≤ y ⬝ᵥ y at hy3
  change x ⬝ᵥ y = -1 at hB
  have hnn : ∀ i, i ≠ j → 0 ≤ standardVector σ j i := fun i hi => standardVector_nonneg hi
  have hle : ∀ i ∈ univ, x i * y i ≤ 0 := fun i _ => by
    refine mul_nonpos_of_add (congrFun hxy i) ?_ (standardVector_le_one (Or.inl ht))
    by_cases hi : i = j
    · simp [hi]
    · linarith [hnn i hi]
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, x i * y i ≠ 0 by rw [show ∑ i, x i * y i = -1 from hB]; norm_num)
  have hle' : ∀ i ∈ univ.erase k, x i * y i ≤ 0 := fun i _ => hle i (mem_univ i)
  have hsum : x k * y k + ∑ i ∈ univ.erase k, x i * y i = -1 := by
    exact (add_sum_erase univ (fun i => x i * y i) (mem_univ k)).trans hB
  have hk0 := hle k (mem_univ k)
  have hnp := Finset.sum_nonpos hle'
  have hk1 : x k * y k = -1 := by omega
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle').1 (by omega)
  wlog hxk : x k = -1 generalizing x y with key
  · have hyk : y k = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hk1 with e | e
      · rw [e] at hk1; omega
      · exact absurd e hxk
    refine key y hy x hx ((add_comm y x).trans hxy) hy3 hx3 (by rwa [dotProduct_comm])
      (fun i hi => by rw [mul_comm]; exact hle i hi) (by rwa [mul_comm])
      (fun i hi => by rw [mul_comm]; exact hle' i hi) ?_ (by rwa [mul_comm]) ?_
      (by rwa [mul_comm]) (fun i hi => by rw [mul_comm]; exact hz i hi) hyk
    · rw [← hsum]
      simp only [mul_comm]
    · simpa only [mul_comm] using hnp
  have hyk : y k = 1 := by rw [hxk] at hk1; omega
  have hvk : standardVector σ j k = 0 := by rw [← congrFun hxy k]; simp [hxk, hyk]
  have hkj : k ≠ j := fun e => by simp [e] at hvk
  have hparts : ∀ i, i ≠ k →
      (x i = 0 ∧ y i = standardVector σ j i) ∨ (x i = standardVector σ j i ∧ y i = 0) :=
    fun i hi => eq_zero_and_eq_of_mul (congrFun hxy i) (hz i (mem_erase.2 ⟨hi, mem_univ i⟩))
  have hyj : x j = 0 ∧ y j = -1 := by
    rcases hparts j hkj.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1, by simpa using e2⟩
    · refine absurd (h.eq_zero_of_nonneg hy fun i => ?_) fun e => by simp [e] at hy3
      by_cases hik : i = k
      · subst hik; omega
      by_cases hij : i = j
      · subst hij; omega
      rcases hparts i hik with ⟨e3, e4⟩ | ⟨e3, e4⟩
      · rw [e4]; exact hnn i hij
      · omega
  have hxnn : ∀ i, i ≠ k → 0 ≤ x i := fun i hik => by
    by_cases hij : i = j
    · subst hij; omega
    have := hnn i hij
    rcases hparts i hik with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> omega
  have hynn : ∀ i, i ≠ j → 0 ≤ y i := fun i hij => by
    by_cases hik : i = k
    · subst hik; omega
    have := hnn i hij
    rcases hparts i hik with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> omega
  have hkj' : k < j := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hkj
    have := h.eq_zero_of_pos_of_gt hy hyj.2 hynn hy3 hlt
    omega
  let B := univ.filter fun i => y i = 1
  have hyB : ∀ i, y i * σ i = (if i ∈ B then σ i else 0) + (if i = j then -σ i else 0) := fun i => by
    by_cases hij : i = j
    · subst hij
      simp [B, hyj.2]
    have h1 : y i = 0 ∨ y i = 1 := by
      by_cases hik : i = k
      · subst hik; omega
      have hb : standardVector σ j i ≤ 1 := standardVector_le_one (Or.inl ht)
      have := hnn i hij
      rcases hparts i hik with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> omega
    rcases h1 with e | e <;> simp [B, e, hij]
  have hsumB : ∑ i ∈ B, σ i = σ j := by
    have e : ∑ i, y i * σ i = 0 := hy
    simp only [hyB, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem,
      univ_inter] at e
    omega
  have hBsub : B ⊆ Iio j := fun i hi => by
    simp only [B, mem_filter, mem_univ, true_and] at hi
    refine mem_Iio.2 (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) ?_)
    · have := h.eq_zero_of_pos_of_gt hy hyj.2 hynn hy3 hlt
      omega
    · intro e
      rw [e, hyj.2] at hi
      omega
  have hkA : k ∉ maxSet σ j := fun hm => by
    simp [standardVector_of_not_isTightAt ht, hkj, hm] at hvk
  obtain ⟨b, hb, hbB, hkb⟩ := Finset.Colex.toColex_le_toColex.1 (toColex_le_maxSet hBsub hsumB)
    (show k ∈ B by simp [B, hyk]) hkA
  have hbk : b ≠ k := fun e => hkA (e ▸ hb)
  have hvb : standardVector σ j b = 1 := by
    simp [standardVector_of_not_isTightAt ht, (lt_of_mem_maxSet hb).ne, hb]
  rcases hparts b hbk with ⟨e3, e4⟩ | ⟨e3, e4⟩
  · exact hbB (by simp [B, e4, hvb])
  · have := h.eq_zero_of_pos_of_gt hx hxk hxnn hx3 (hkb.lt_of_ne hbk.symm)
    omega

/-- At a tight index the entry exceeds every earlier one. -/
theorem lt_of_isTightAt (h : IsChangemaker σ) {i t : Fin (n + 1)} (ht : IsTightAt σ t)
    (hi : i < t) : σ i < σ t := by
  rw [show σ t = _ from ht]
  have := single_le_sum (f := σ) (fun x _ => (h.pos x).le) (mem_Iio.2 hi)
  omega

/-- The difference of two tight standard vectors is irreducible. -/
theorem not_isReducible_tight_sub_tight (h : IsChangemaker σ) {t j : Fin (n + 1)} (ht0 : t ≠ 0)
    (hj : j ≠ 0) (htj : t < j) (ht : IsTightAt σ t) (hjt : IsTightAt σ j) :
    ¬ IsReducible (perpForm σ) (h.standard hj - h.standard ht0) := by
  refine not_isReducible_of_forall fun x y hx hy hx0 hy0 hxy hB => ?_
  change x + y = standardVector σ j - standardVector σ t at hxy
  have hv : ∀ i, (standardVector σ j - standardVector σ t) i =
      if i = j then -1 else if i = t then 2 else if t < i ∧ i < j then 1 else 0 := fun i => by
    simp only [Pi.sub_apply, standardVector_of_isTightAt hjt, standardVector_of_isTightAt ht]
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at htj ht0 hj ⊢
    split_ifs <;> omega
  obtain ⟨z, k, hz, hkj, hkt, hvk, hzk, hzt, hzj, hzb⟩ :=
    h.exists_part_of_reducible hx hy hx0 hy0 hxy hB (a := t) (j := j) (by simp [hv, htj.ne])
      (by simp [hv]) (fun i h1 h2 => by simp only [hv, h1, h2, if_false]; split_ifs <;> omega)
  have hkt' : k < t := by
    rw [hv, if_neg hkj.ne, if_neg hkt] at hvk
    by_contra hlt
    rw [if_pos ⟨(not_lt.1 hlt).lt_of_ne hkt.symm, hkj⟩] at hvk
    omega
  have hnn : ∀ i ∈ (univ.erase k).erase t, 0 ≤ z i * σ i := fun i hi => by
    by_cases hij : i = j
    · simp [hij, hzj]
    · exact mul_nonneg (hzb i (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi) hij).1
        (h.pos i).le
  have e : ∑ i, z i * σ i = 0 := hz
  rw [← add_sum_erase _ _ (mem_univ k),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hkt.symm, mem_univ t⟩), hzk, hzt] at e
  have := Finset.sum_nonneg hnn
  have := h.lt_of_isTightAt ht hkt'
  omega

/-- If `v_j = -e_j + e_{j-1} + e_t` with `j > t + 1` and `v_t` tight, then `v_j + v_t` is
irreducible. -/
theorem not_isReducible_add_tight (h : IsChangemaker σ) {t i j : Fin (n + 1)} (ht0 : t ≠ 0)
    (hj : j ≠ 0) (hti : t < i) (hij : (i : ℕ) + 1 = j) (ht : IsTightAt σ t)
    (hjv : ∀ l, standardVector σ j l = if l = j then -1 else if l = i ∨ l = t then 1 else 0) :
    ¬ IsReducible (perpForm σ) (h.standard hj + h.standard ht0) := by
  refine not_isReducible_of_forall fun x y hx hy hx0 hy0 hxy hB => ?_
  change x + y = standardVector σ j + standardVector σ t at hxy
  have hv : ∀ l, (standardVector σ j + standardVector σ t) l =
      if l = j then -1 else if l = 0 then 2 else if l = i ∨ l < t then 1 else 0 := fun l => by
    simp only [Pi.add_apply, hjv, standardVector_of_isTightAt ht]
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at hti ht0 hj ⊢
    split_ifs <;> omega
  obtain ⟨z, k, hz, hkj, hk0, hvk, hzk, hz0, hzj, hzb⟩ :=
    h.exists_part_of_reducible hx hy hx0 hy0 hxy hB (a := 0) (j := j) (by simp [hv, hj.symm])
      (by simp [hv]) (fun l h1 h2 => by simp only [hv, h1, h2, if_false]; split_ifs <;> omega)
  rw [hv, if_neg hkj.ne, if_neg hk0] at hvk
  have hk : t ≤ k ∧ k < i := by
    by_cases hc : k = i ∨ k < t
    · rw [if_pos hc] at hvk; omega
    · simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at hc hkj ⊢
      omega
  have hi0 : z i = 0 := by
    have hbi := hzb i hk.2.ne' ((Fin.zero_le t).trans_lt hti).ne' (fun e => by
      simp [Fin.ext_iff] at e; omega)
    by_contra hne
    have hnn : ∀ l ∈ ((univ.erase k).erase 0).erase i, 0 ≤ z l * σ l := fun l hl => by
      simp only [mem_erase] at hl
      by_cases hlj : l = j
      · simp [hlj, hzj]
      · exact mul_nonneg (hzb l hl.2.2.1 hl.2.1 hlj).1 (h.pos l).le
    have e : ∑ l, z l * σ l = 0 := hz
    rw [← add_sum_erase _ _ (mem_univ k),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hk0.symm, mem_univ (0 : Fin (n + 1))⟩),
      ← add_sum_erase _ _ (mem_erase.2 ⟨((Fin.zero_le t).trans_lt hti).ne',
        mem_erase.2 ⟨hk.2.ne', mem_univ i⟩⟩), hzk, hz0, h.zero_eq] at e
    have := Finset.sum_nonneg hnn
    have := h.monotone hk.2.le
    have := h.pos i
    have := mul_le_mul_of_nonneg_right (show 1 ≤ z i by omega) (h.pos i).le
    linarith
  have hle : ∀ l ∈ univ.erase k, z l * σ l ≤ if l < t then σ l else 0 := fun l hl => by
    by_cases hl0 : l = 0
    · subst hl0; simp [hz0, Fin.pos_iff_ne_zero.2 ht0]
    by_cases hlj : l = j
    · subst hlj; rw [hzj, zero_mul]; split_ifs <;> linarith [h.pos l]
    by_cases hli : l = i
    · subst hli; rw [hi0, zero_mul]; split_ifs <;> linarith [h.pos l]
    have hb := hzb l (ne_of_mem_erase hl) hl0 hlj
    rw [hv, if_neg hlj, if_neg hl0] at hb
    have hp := (h.pos l).le
    split_ifs with hlt
    · rw [if_pos (Or.inr hlt)] at hb; nlinarith [hb.1, hb.2]
    · rw [if_neg (by simp [hli, hlt])] at hb
      rw [show z l = 0 by omega, zero_mul]
  have e : ∑ l, z l * σ l = 0 := hz
  rw [← add_sum_erase _ _ (mem_univ k), hzk] at e
  have h1 := sum_le_sum hle
  have h2 : ∑ l ∈ univ.erase k, (if l < t then σ l else 0) = ∑ l ∈ Iio t, σ l := by
    rw [← sum_filter]
    congr 1
    ext l
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio, and_iff_right_iff_imp]
    exact fun hlt => (hlt.trans_le hk.1).ne
  have h3 := h.monotone hk.1
  have h4 : σ t = _ := ht
  omega

/-- If `v_t` is tight and `v_{t+1}` is `-e_{t+1}` plus all earlier unit vectors, then
`v_{t+1} - v_t` is irreducible. -/
theorem not_isReducible_succ_sub_tight (h : IsChangemaker σ) {t j : Fin (n + 1)} (ht0 : t ≠ 0)
    (hj : j ≠ 0) (htj : (t : ℕ) + 1 = j) (ht : IsTightAt σ t)
    (hjv : ∀ l, standardVector σ j l = if l = j then -1 else if l < j then 1 else 0) :
    ¬ IsReducible (perpForm σ) (h.standard hj - h.standard ht0) := by
  refine not_isReducible_of_forall fun x y hx hy hx0 hy0 hxy hB => ?_
  change x + y = standardVector σ j - standardVector σ t at hxy
  have hlt : t < j := by rw [Fin.lt_def]; omega
  have hv : ∀ l, (standardVector σ j - standardVector σ t) l =
      if l = j then -1 else if l = t then 2 else if l = 0 then -1 else 0 := fun l => by
    simp only [Pi.sub_apply, hjv, standardVector_of_isTightAt ht]
    simp only [ne_eq, Fin.ext_iff, Fin.lt_def, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at hlt ht0 hj ⊢
    split_ifs <;> omega
  have hσ0 := h.zero_eq
  have ht' : σ t = 1 + ∑ l ∈ Iio t, σ l := ht
  have hjt : σ t < σ j := by
    have hd := h.standardVector_dotProduct hj
    have hs : standardVector σ j ⬝ᵥ σ = -σ j + ∑ l ∈ Iio j, σ l := by
      have he : ∀ l, standardVector σ j l * σ l =
          (if l = j then -σ l else 0) + (if l ∈ Iio j then σ l else 0) := fun l => by
        rw [hjv]
        by_cases h1 : l = j
        · simp [h1]
        by_cases h2 : l < j <;> simp [h1, h2]
      simp only [dotProduct, he, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_mem,
        univ_inter]
    have hins : Iio j = insert t (Iio t) := by
      ext l
      simp only [mem_Iio, mem_insert, Fin.ext_iff, Fin.lt_def]
      omega
    rw [hs, hins, sum_insert (by simp)] at hd
    have := single_le_sum (f := σ) (fun l _ => (h.pos l).le)
      (mem_Iio.2 (Fin.pos_iff_ne_zero.2 ht0))
    omega
  have hbd : ∀ l, l ≠ t → -1 ≤ (standardVector σ j - standardVector σ t) l ∧
      (standardVector σ j - standardVector σ t) l ≤ 1 := fun l hl => by
    simp only [hv, hl, if_false]; split_ifs <;> omega
  have h0t : (0 : Fin (n + 1)) < t := Fin.pos_iff_ne_zero.2 ht0
  -- a part that is `1` at `t` and at most `0` elsewhere, except possibly at `j`, is impossible
  have key : ∀ z : Fin (n + 1) → ℤ, z ⬝ᵥ σ = 0 → z t = 1 → z j = 0 → (z 0 = 0 ∨ z 0 = -1) →
      (∀ l, l ≠ t → l ≠ j → l ≠ 0 → z l = 0) → False := fun z hz hzt hzj hz0 hrest => by
    have e : ∑ l, z l * σ l = 0 := hz
    rw [← add_sum_erase _ _ (mem_univ t),
      ← add_sum_erase _ _ (mem_erase.2 ⟨h0t.ne, mem_univ (0 : Fin (n + 1))⟩)] at e
    rw [sum_eq_zero fun l hl => ?_] at e
    · have := h.lt_of_isTightAt ht h0t
      rcases hz0 with e0 | e0 <;> rw [hzt, e0, hσ0] at e <;> omega
    · simp only [mem_erase] at hl
      by_cases hlj : l = j
      · simp [hlj, hzj]
      · simp [hrest l hl.2.1 hlj hl.1]
  rcases decompose_two hxy hB (a := t) (by simp [hv, hlt.ne]) hbd with
    hz | ⟨⟨hxt, hyt⟩, hz | ⟨k, hkt, hk, hz⟩⟩
  · have hadd := congrFun hxy t
    simp only [Pi.add_apply, hv, hlt.ne, if_false, if_true] at hadd
    rcases eq_zero_and_eq_of_mul hadd (hz t) with ⟨e1, -⟩ | ⟨-, e1⟩
    · refine hx0 (neg_eq_zero.1 (h.eq_zero_of_nonneg (by rw [neg_dotProduct, hx, neg_zero])
        fun l => ?_))
      have hl : l ≠ t → (standardVector σ j - standardVector σ t) l ≤ 0 := fun hl => by
        simp only [hv, hl, if_false]; split_ifs <;> omega
      by_cases hlt' : l = t
      · simp [hlt', e1]
      rcases eq_zero_and_eq_of_mul (congrFun hxy l) (hz l) with ⟨e, -⟩ | ⟨e, -⟩
      · simp [e]
      · simp only [Pi.neg_apply, e]; linarith [hl hlt']
    · refine hy0 (neg_eq_zero.1 (h.eq_zero_of_nonneg (by rw [neg_dotProduct, hy, neg_zero])
        fun l => ?_))
      have hl : l ≠ t → (standardVector σ j - standardVector σ t) l ≤ 0 := fun hl => by
        simp only [hv, hl, if_false]; split_ifs <;> omega
      by_cases hlt' : l = t
      · simp [hlt', e1]
      rcases eq_zero_and_eq_of_mul (congrFun hxy l) (hz l) with ⟨-, e⟩ | ⟨-, e⟩
      · simp only [Pi.neg_apply, e]; linarith [hl hlt']
      · simp [e]
  · have hp : ∀ l, l ≠ t → (x l = 0 ∧ y l = (standardVector σ j - standardVector σ t) l) ∨
        (x l = (standardVector σ j - standardVector σ t) l ∧ y l = 0) :=
      fun l hl => eq_zero_and_eq_of_mul (congrFun hxy l) (hz l hl)
    have h0v : (standardVector σ j - standardVector σ t) 0 = -1 := by
      simp [hv, hj.symm, ht0.symm]
    have hrest : ∀ l, l ≠ t → l ≠ j → l ≠ 0 → x l = 0 ∧ y l = 0 := fun l h1 h2 h3 => by
      have := hp l h1
      simp only [hv, h1, h2, h3, if_false] at this
      omega
    have h00 := hp 0 h0t.ne
    rw [h0v] at h00
    rcases hp j hlt.ne' with ⟨e1, -⟩ | ⟨-, e1⟩
    · exact key x hx hxt e1 (by omega) fun l h1 h2 h3 => (hrest l h1 h2 h3).1
    · exact key y hy hyt e1 (by omega) fun l h1 h2 h3 => (hrest l h1 h2 h3).2
  · wlog hyk : y k = -1 generalizing x y with hwlog
    · have hxk : x k = -1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hk with e | e
        · rw [e] at hk; omega
        · exact e
      exact hwlog y x hy hx hy0 hx0 (by rwa [dotProduct_comm]) ((add_comm y x).trans hxy) hyt hxt
        (by rwa [mul_comm]) (fun l h1 h2 => by rw [mul_comm]; exact hz l h1 h2) hxk
    have hvk : (standardVector σ j - standardVector σ t) k = 0 := by
      rw [← congrFun hxy k, Pi.add_apply]
      rw [hyk] at hk ⊢
      omega
    have hkj : k ≠ j := fun e => by simp [hv, e] at hvk
    have hk0 : k ≠ 0 := fun e => by simp [hv, e, hj.symm, ht0.symm] at hvk
    have hp : ∀ l, l ≠ t → l ≠ k → y l = 0 ∨ y l = (standardVector σ j - standardVector σ t) l :=
      fun l h1 h2 => (eq_zero_and_eq_of_mul (congrFun hxy l) (hz l h1 h2)).elim
        (fun e => Or.inr e.2) (fun e => Or.inl e.2)
    have hy00 := hp 0 h0t.ne hk0.symm
    have hyj0 := hp j hlt.ne' hkj.symm
    simp only [hv, hj.symm, ht0.symm, if_true, if_false] at hy00
    simp only [hv, if_true] at hyj0
    have e : ∑ l, y l * σ l = 0 := hy
    rw [← add_sum_erase _ _ (mem_univ t),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hkt, mem_univ k⟩),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hk0.symm, mem_erase.2 ⟨h0t.ne, mem_univ _⟩⟩),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hj, mem_erase.2 ⟨hkj.symm,
        mem_erase.2 ⟨hlt.ne', mem_univ j⟩⟩⟩),
      sum_eq_zero (fun l hl => ?_), hyt, hyk, hσ0] at e
    · rcases lt_or_gt_of_ne hkt with hlt' | hlt'
      · have := h.pos k
        have hsum : σ 0 + σ k ≤ ∑ l ∈ Iio t, σ l := by
          rw [← sum_pair hk0.symm]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => (h.pos l).le
          simp [insert_subset_iff, h0t, hlt']
        rcases hy00 with e0 | e0 <;> rcases hyj0 with e1 | e1 <;> rw [e0, e1] at e <;> omega
      · have := h.pos k
        have hle : σ j ≤ σ k := h.monotone (by
          simp only [Fin.lt_def, Fin.le_def] at hlt' ⊢; omega)
        rcases hy00 with e0 | e0 <;> rcases hyj0 with e1 | e1 <;> rw [e0, e1] at e <;> omega
    · simp only [mem_erase] at hl
      have := hp l hl.2.2.2.1 hl.2.2.1
      simp only [hv, hl.1, hl.2.1, hl.2.2.2.1, if_false, or_self] at this
      rw [this, zero_mul]

end IsChangemaker

end Greene
