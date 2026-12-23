import Canon.Lemmas.LieSuper.Ladder.BrauerTensor
import Canon.LieSuper.Classical

/-!
# The form of `osp(m|2n)` in normal shape

The standard form of the orthosymplectic Lie superalgebra `osp(m|2n)`, with Gram matrix
`LieSuperalgebraB.ospForm`, pairs every basis vector with exactly one basis vector: an even
basis vector with itself, with value `1`, and the `i`-th vector of the first half of the odd
basis with the `i`-th vector of the second half, with values `-1` and `1` in the two orders.
This is a form in normal shape in the sense of `LieSuper.FormData`, and a matrix `X` preserves
the form in the graded sense exactly when the tensor `X a (bar b) * γ b` with two indices is
antisymmetric in the graded sense.

## Main definitions

* `LieSuper.ospFormData`: the degrees, the partners and the values of the form of `osp(m|2n)`.

## Main results

* `LieSuper.ospForm_apply`: the Gram matrix `ospForm` is the Gram matrix of `ospFormData`.
* `LieSuper.mem_ospSubmodule_iff_ospFormData`: the matrices of `osp(m|2n)` are those whose
  tensor with two indices is antisymmetric.
* `LieSuper.ospFormData_δ`: the value of a closed loop is `m - 2 n`.
-/

open Matrix

namespace LieSuper

open LieSuperalgebraB

variable (K : Type*) [Field K] (m n : ℕ)

/-- The form of `osp(m|2n)` in normal shape: the `m` even basis vectors are their own partners,
with value `1`; the partner of the `i`-th vector of the first half of the `2n` odd basis vectors
is the `i`-th vector of the second half, with value `-1`, and conversely, with value `1`. -/
def ospFormData : FormData K (Fin m ⊕ (Fin n ⊕ Fin n)) where
  ε := blockParity (Fin m) (Fin n ⊕ Fin n)
  bar := Sum.elim Sum.inl (fun j => Sum.inr j.swap)
  γ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (fun _ => 1))
  bar_bar := by rintro (a | a | a) <;> rfl
  ε_bar := by rintro (a | a | a) <;> rfl
  γ_mul_self := by rintro (a | a | a) <;> simp
  γ_bar := by rintro (a | a | a) <;> simp [blockParity]

variable {K m n}

/-- The Gram matrix of the standard form of `osp(m|2n)` is the Gram matrix of `ospFormData`:
its entry at `a`, `b` is the value `γ a` if `b` is the partner of `a`, and zero otherwise. -/
theorem ospForm_apply (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    ospForm K m n a b = (ospFormData K m n).G a b := by
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [ospForm, ospFormData, FormData.G, Matrix.J, Matrix.one_apply, eq_comm, neg_ite]

/-- The entries of `Xᵀ G` for the Gram matrix `G` of the form of `osp(m|2n)`. -/
theorem transpose_mul_ospForm_apply
    (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) K)
    (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    (Xᵀ * ospForm K m n) a b =
      X ((ospFormData K m n).bar b) a * (ospFormData K m n).γ ((ospFormData K m n).bar b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((ospFormData K m n).bar b)]
  · rw [ospForm_apply, FormData.G, FormData.bar_bar, if_pos rfl, transpose_apply]
  · intro c _ hc
    rw [ospForm_apply, FormData.G, if_neg, mul_zero]
    rintro rfl
    exact hc ((ospFormData K m n).bar_bar c).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of `G X` for the Gram matrix `G` of the form of `osp(m|2n)`. -/
theorem ospForm_mul_apply (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) K)
    (a b : Fin m ⊕ (Fin n ⊕ Fin n)) :
    (ospForm K m n * X) a b =
      (ospFormData K m n).γ a * X ((ospFormData K m n).bar a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((ospFormData K m n).bar a)]
  · rw [ospForm_apply, FormData.G, if_pos rfl]
  · intro c _ hc
    rw [ospForm_apply, FormData.G, if_neg hc, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A matrix `X` lies in `osp(m|2n)` exactly when the tensor `X a (bar b) * γ b` with two
indices is antisymmetric in the graded sense: exchanging the two indices multiplies it by `-1`,
and by `1` if both indices are odd. -/
theorem mem_ospSubmodule_iff_ospFormData
    (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) K) :
    X ∈ ospSubmodule K m n ↔ ∀ a b,
      X b ((ospFormData K m n).bar a) * (ospFormData K m n).γ a =
        -((ospFormData K m n).κ a b *
          (X a ((ospFormData K m n).bar b) * (ospFormData K m n).γ b)) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have key : X ∈ ospSubmodule K m n ↔ ∀ a b,
      X ((ospFormData K m n).bar b) a * (ospFormData K m n).γ ((ospFormData K m n).bar b) +
        (-1 : K) ^ (((ospFormData K m n).ε a + (ospFormData K m n).ε b).val *
          ((ospFormData K m n).ε a).val) *
          ((ospFormData K m n).γ a * X ((ospFormData K m n).bar a) b) = 0 := by
    change (∀ a b, (Xᵀ * ospForm K m n) a b + _ * (ospForm K m n * X) a b = 0) ↔ _
    simp only [transpose_mul_ospForm_apply, ospForm_mul_apply]
    rfl
  rw [key]
  set F := ospFormData K m n
  constructor
  · intro h a b
    have h' := h (F.bar a) (F.bar b)
    rw [F.bar_bar, F.bar_bar, F.ε_bar, F.ε_bar, F.γ_bar a] at h'
    have hγa := F.γ_mul_self a
    have hγb := F.γ_mul_self b
    rcases F.ε_cases a with ha | ha <;> rcases F.ε_cases b with hb | hb <;>
      simp only [ha, hb, FormData.κ, h01, h11, ZMod.val_zero, ZMod.val_one, mul_zero, mul_one,
        zero_add, add_zero, pow_zero, pow_one, one_mul, if_true, if_false, and_self, and_true,
        and_false] at h' ⊢
    · linear_combination (F.γ a * F.γ b) * h' - (X b (F.bar a) * F.γ a) * hγb -
        (F.γ b * X a (F.bar b)) * hγa
    · linear_combination (F.γ a * F.γ b) * h' - (X b (F.bar a) * F.γ a) * hγb -
        (F.γ b * X a (F.bar b)) * hγa
    · linear_combination (F.γ a * F.γ b) * h' - (X b (F.bar a) * F.γ a) * hγb -
        (F.γ b * X a (F.bar b)) * hγa
    · linear_combination (F.γ a * F.γ b) * h' - (X b (F.bar a) * F.γ a) * hγb +
        (F.γ b * X a (F.bar b)) * hγa
  · intro h a b
    have h' := h (F.bar a) (F.bar b)
    rw [F.bar_bar, F.bar_bar, F.κ_bar_left, F.κ_bar_right, F.γ_bar a, F.γ_bar b] at h'
    rw [F.γ_bar b]
    have hγa := F.γ_mul_self a
    have hγb := F.γ_mul_self b
    rcases F.ε_cases a with ha | ha <;> rcases F.ε_cases b with hb | hb <;>
      simp only [ha, hb, FormData.κ, h01, h11, ZMod.val_zero, ZMod.val_one, mul_zero, mul_one,
        zero_add, add_zero, pow_zero, pow_one, one_mul, if_true, if_false, and_self, and_true,
        and_false] at h' ⊢
    · linear_combination (F.γ a * F.γ b) * h' - (X (F.bar b) a * F.γ b) * hγa -
        (X (F.bar a) b * F.γ a) * hγb
    · linear_combination -(F.γ a * F.γ b) * h' + (X (F.bar b) a * F.γ b) * hγa -
        (X (F.bar a) b * F.γ a) * hγb
    · linear_combination -(F.γ a * F.γ b) * h' - (X (F.bar b) a * F.γ b) * hγa +
        (X (F.bar a) b * F.γ a) * hγb
    · linear_combination (F.γ a * F.γ b) * h' + (X (F.bar b) a * F.γ b) * hγa -
        (X (F.bar a) b * F.γ a) * hγb

variable (K m n)

/-- The value of a closed loop for the form of `osp(m|2n)` is the superdimension `m - 2 n`. -/
theorem ospFormData_δ : (ospFormData K m n).δ = (m : K) - 2 * n := by
  have h : ∀ q, (ospFormData K m n).γ q * (ospFormData K m n).Gi q ((ospFormData K m n).bar q) =
      Sum.elim (fun _ => (1 : K)) (fun _ => -1) q := by
    rintro (q | q | q) <;> simp [FormData.Gi, ospFormData]
  rw [FormData.δ, Finset.sum_congr rfl fun q _ => h q, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_sum, nsmul_eq_mul, mul_one, mul_neg, Nat.cast_add]
  ring

end LieSuper
