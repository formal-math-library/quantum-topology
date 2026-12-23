import Canon.Lemmas.FurtherTheorems.IndexFour.CycleCount
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Conjugation on the tensor powers of the matrices of size two

A matrix `g` of size two acts on the `k`-th tensor power of `ℂ² ⊗ ℂ²` by `g` on the first and by the
conjugate of `g` on the second factors. For a unitary `g` this is the conjugation by `g` on the
tensor power of the matrices of size two. If `g` is diagonal with entries `z` and `z⁻¹` and `z` is
not a root of unity, a fixed vector is supported on the labels of height zero, and there are as many
of these as closed walks of length `2 k` on the two-sided path.

## Main definitions

* `FurtherTheorems.IndexFour.action g k`: the matrix of `g` on the tensor power.
* `FurtherTheorems.IndexFour.fixed g h k`: the common fixed vectors of two matrices.

## Main results

* `FurtherTheorems.IndexFour.finrank_fixed_le`: a bound by the central binomial coefficient.
-/

open Matrix
open scoped ComplexConjugate

namespace FurtherTheorems.IndexFour

/-- The matrix of `g` on the `k`-th tensor power of `ℂ² ⊗ ℂ²`: `g` on the first factors and its
conjugate on the second ones. -/
def action (g : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Matrix (Fin k → Fin 2 × Fin 2) (Fin k → Fin 2 × Fin 2) ℂ :=
  of fun p q => ∏ i, g (p i).1 (q i).1 * conj (g (p i).2 (q i).2)

/-- The identity acts as the identity. -/
theorem action_one (k : ℕ) : action 1 k = 1 := by
  ext p q
  have h : ∀ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (p i).1 (q i).1 *
      conj ((1 : Matrix (Fin 2) (Fin 2) ℂ) (p i).2 (q i).2) = if p i = q i then 1 else 0 :=
    fun i => by
      simp only [one_apply, Prod.ext_iff]
      split_ifs <;> simp_all
  rw [action, of_apply, Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_zero, one_apply,
    Finset.prod_const_one]
  by_cases hpq : p = q
  · rw [if_pos fun i _ => congrFun hpq i, if_pos hpq]
  · rw [if_neg fun h' => hpq (funext fun i => h' i (Finset.mem_univ i)), if_neg hpq]

/-- Products act as products. -/
theorem action_mul (g h : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    action (g * h) k = action g k * action h k := by
  ext p q
  have hstep : ∀ a b : Fin 2 × Fin 2, (g * h) a.1 b.1 * conj ((g * h) a.2 b.2) =
      ∑ c : Fin 2 × Fin 2, g a.1 c.1 * conj (g a.2 c.2) * (h c.1 b.1 * conj (h c.2 b.2)) :=
    fun a b => by
      simp only [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_add, map_mul]
      ring
  rw [mul_apply, action, of_apply, Finset.prod_congr rfl fun i _ => hstep (p i) (q i),
    Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib

/-- The difference of the numbers of ones on the second and on the first factors of a label. -/
def height {k : ℕ} (p : Fin k → Fin 2 × Fin 2) : ℤ :=
  ∑ i, (((p i).2 : ℕ) - ((p i).1 : ℕ) : ℤ)

/-- A diagonal matrix with inverse entries of absolute value one acts by powers of the square of
its entry. -/
theorem action_diagonal {z : ℂ} (hz : z * conj z = 1) (k : ℕ) :
    action (diagonal ![z, conj z]) k = diagonal fun p => (z ^ 2) ^ height p := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hinv : conj z = z⁻¹ := eq_inv_of_mul_eq_one_right hz
  have hstep : ∀ a b : Fin 2 × Fin 2,
      (diagonal ![z, conj z] : Matrix (Fin 2) (Fin 2) ℂ) a.1 b.1 *
        conj ((diagonal ![z, conj z] : Matrix (Fin 2) (Fin 2) ℂ) a.2 b.2) =
      if a = b then (z ^ 2) ^ ((a.2 : ℕ) - (a.1 : ℕ) : ℤ) else 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      simp [hinv, hz0, sq]
  have hsum : ∀ (s : Finset (Fin k)) (n : Fin k → ℤ),
      ∏ i ∈ s, (z ^ 2) ^ n i = (z ^ 2) ^ ∑ i ∈ s, n i := fun s n => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (pow_ne_zero 2 hz0), ih]
  ext p q
  rw [action, of_apply, Finset.prod_congr rfl fun i _ => hstep (p i) (q i), Finset.prod_ite_zero,
    diagonal_apply, hsum]
  by_cases hpq : p = q
  · rw [if_pos fun i _ => congrFun hpq i, if_pos hpq]
    rfl
  · rw [if_neg fun h' => hpq (funext fun i => h' i (Finset.mem_univ i)), if_neg hpq]

/-- The numbers of labels of each height are those of the walks on the two-sided path, in steps of
length two. -/
theorem card_height (k : ℕ) (v : ℤ) :
    (Finset.univ.filter fun p : Fin k → Fin 2 × Fin 2 => height p = v).card =
      stepCount (1 : ℤ) (2 * k) (2 * v) := by
  induction k generalizing v with
  | zero =>
    rw [mul_zero, stepCount_zero, Finset.card_filter, Fintype.sum_unique]
    exact if_congr (by simp [height, eq_comm]) rfl rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, stepCount_succ, stepCount_succ, stepCount_succ,
      show 2 * v + 1 + 1 = 2 * (v + 1) by ring, show 2 * v + 1 - 1 = 2 * v by ring,
      show 2 * v - 1 + 1 = 2 * v by ring, show 2 * v - 1 - 1 = 2 * (v - 1) by ring, ← ih, ← ih,
      ← ih]
    simp only [Finset.card_filter]
    rw [← (Fin.consEquiv fun _ => Fin 2 × Fin 2).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h : ∀ (a : Fin 2 × Fin 2) (p : Fin k → Fin 2 × Fin 2),
        height ((Fin.consEquiv fun _ => Fin 2 × Fin 2) (a, p)) =
          ((a.2 : ℕ) - (a.1 : ℕ) : ℤ) + height p := fun a p => by
      rw [height, Fin.sum_univ_succ]
      rfl
    simp only [h]
    have e1 (p : Fin k → Fin 2 × Fin 2) :
        ((((1 : Fin 2) : ℕ) - ((0 : Fin 2) : ℕ) : ℤ) + height p = v) ↔ height p = v - 1 := by
      simp only [Fin.val_one, Fin.val_zero]
      omega
    have e2 (p : Fin k → Fin 2 × Fin 2) :
        ((((0 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ) : ℤ) + height p = v) ↔ height p = v + 1 := by
      simp only [Fin.val_one, Fin.val_zero]
      omega
    simp only [e1, e2, sub_self, zero_add]
    ring

/-- The common fixed vectors of two matrices on the tensor power. -/
def fixed (g h : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) : Submodule ℂ ((Fin k → Fin 2 × Fin 2) → ℂ) where
  carrier := {x | action g k *ᵥ x = x ∧ action h k *ᵥ x = x}
  add_mem' hx hy := ⟨by rw [mulVec_add, hx.1, hy.1], by rw [mulVec_add, hx.2, hy.2]⟩
  zero_mem' := ⟨mulVec_zero _, mulVec_zero _⟩
  smul_mem' c x hx := ⟨by rw [mulVec_smul, hx.1], by rw [mulVec_smul, hx.2]⟩

/-- A fixed vector vanishes at the labels of nonzero height. -/
theorem eq_zero_of_height_ne_zero {z : ℂ} (hz : z * conj z = 1) (hroot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1)
    {h : Matrix (Fin 2) (Fin 2) ℂ} {k : ℕ} {x : (Fin k → Fin 2 × Fin 2) → ℂ}
    (hx : x ∈ fixed (diagonal ![z, conj z]) h k) {p : Fin k → Fin 2 × Fin 2} (hp : height p ≠ 0) :
    x p = 0 := by
  have h1 := congrFun hx.1 p
  rw [action_diagonal hz, mulVec_diagonal] at h1
  by_contra h0
  have h2 : (z ^ 2) ^ height p = 1 := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rcases Int.natAbs_eq (height p) with h3 | h3
  · rw [h3, zpow_natCast, ← pow_mul] at h2
    exact hroot _ (by omega) h2
  · rw [h3, zpow_neg, inv_eq_one, zpow_natCast, ← pow_mul] at h2
    exact hroot _ (by omega) h2

/-- **The fixed vectors are at most as many as the closed walks on the two-sided path.** -/
theorem finrank_fixed_le {z : ℂ} (hz : z * conj z = 1) (hroot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1)
    (h : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Module.finrank ℂ (fixed (diagonal ![z, conj z]) h k) ≤ k.centralBinom := by
  let S := {p : Fin k → Fin 2 × Fin 2 // height p = 0}
  let f : fixed (diagonal ![z, conj z]) h k →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x p => x.1 p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (funext fun p => ?_)
    by_cases hp : height p = 0
    · exact congrFun hx ⟨p, hp⟩
    · exact eq_zero_of_height_ne_zero hz hroot x.2 hp
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans (le_of_eq ?_)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, card_height, mul_zero,
    stepCount_two_mul (n := 0) _ (fun z => by simp), cycleCount_of_lt (.inl rfl)]

end FurtherTheorems.IndexFour
