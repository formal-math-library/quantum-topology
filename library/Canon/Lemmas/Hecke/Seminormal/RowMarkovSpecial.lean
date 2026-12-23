/-
Markov traces at one row at the parameters of the `sl_N` specialisation.
-/
import Canon.Lemmas.Hecke.Seminormal.RowMarkov
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Mathlib.Tactic.FieldSimp

/-!
# The rows at `v = s ^ (-N)`

With `t = s ^ 2`, a circle worth `δ = (s ^ N - s ^ (-N)) / (s - s⁻¹)` and the last generator worth
`z = s ^ (N + 1)`, the value of a Markov trace at the row with `k` cells is the complete function
of degree `k` of `s ^ (1 - N), s ^ (3 - N), …, s ^ (N - 1)`.

* `HeckeAlgebraB.ContentRep.markov_matUnit_row_eq_completeHom`: this statement.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram JacobiTrudi Finset

/-- **The rows at `v = s ^ (-N)`.** -/
theorem markov_matUnit_row_eq_completeHom {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (ht : Admissible (s ^ 2)) (N : ℕ)
    (τ : ∀ m, HeckeAlgebraB K (((s ^ 2 : Kˣ) : K) - 1) ((s ^ 2 : Kˣ) : K) m →ₗ[K] K) (δ : K)
    (hδ : δ * ((s : K) - ((s⁻¹ : Kˣ) : K)) =
      ((s ^ (N : ℤ) : Kˣ) : K) - ((s ^ (-(N : ℤ)) : Kˣ) : K))
    (h1 : τ 1 1 = δ) (hcomm : ∀ m x y, τ m (x * y) = τ m (y * x))
    (hincl : ∀ m x, τ (m + 1 + 1) (incl _ _ (Nat.le_succ (m + 1)) x) = δ * τ (m + 1) x)
    (hmark : ∀ m x, τ (m + 1 + 1) (incl _ _ (Nat.le_succ (m + 1)) x *
      T _ _ (n := m + 2) (Fin.last m)) = ((s ^ ((N : ℤ) + 1) : Kˣ) : K) * τ (m + 1) x) (k : ℕ) :
    τ (k + 1) (matUnit ht (Std.row (k + 1)) (Std.row (k + 1))) =
      completeHom (fun a : Fin N => ((s ^ (2 * (a : ℤ) + 1 - N) : Kˣ) : K)) (k + 1) := by
  set e : ℤ → K := fun a => ((s ^ a : Kˣ) : K) with he
  have hadd : ∀ a b : ℤ, e (a + b) = e a * e b := fun a b => by
    rw [he]
    show ((s ^ (a + b) : Kˣ) : K) = _
    rw [zpow_add, Units.val_mul]
  have hne : ∀ a : ℤ, a ≠ 0 → e a - e (-a) ≠ 0 := fun a ha h => hs (isOfFinOrder_iff_zpow_eq_one.2
    ⟨a + a, by omega, by
      have h1 : (s ^ a : Kˣ) = s ^ (-a) := Units.ext (sub_eq_zero.1 h)
      rw [zpow_add]
      nth_rw 2 [h1]
      rw [zpow_neg, mul_inv_cancel]⟩)
  have he0 : e 0 = 1 := by simp [he]
  have hz : ((s : K) - ((s⁻¹ : Kˣ) : K)) = e 1 - e (-1) := by simp [he]
  have hqn : ∀ j : ℤ, qnum (s ^ 2) j * (e 1 - e (-1)) = e (j - 1) * (e j - e (-j)) := fun j => by
    have h : ((((s ^ 2 : Kˣ) : K)) - 1) * qnum (s ^ 2) j = zp (s ^ 2) j - 1 :=
      sub_one_mul_qnum _ j
    have h2 : ((s ^ 2 : Kˣ) : K) = e 2 := by simp [he]
    have h3 : zp (s ^ 2) j = e (2 * j) := by
      simp only [zp, he, zpow_mul]
      norm_cast
    rw [h2, h3, show (2 : ℤ) = 1 + 1 by norm_num, hadd, show (1 + 1) * j = j + j by ring, hadd]
      at h
    have a1 : e (j - 1) = e j * e (-1) := by rw [← hadd, sub_eq_add_neg]
    have a2 : e 1 * e (-1) = 1 := by rw [← hadd, add_neg_cancel, he0]
    have a3 : e j * e (-j) = 1 := by rw [← hadd, add_neg_cancel, he0]
    rw [a1]
    linear_combination e (-1) * h + (-(e 1) * qnum (s ^ 2) j) * a2 + (e (-1)) * a3
  have key := markov_matUnit_row_mul_prod ht τ δ _ h1 hcomm hincl hmark k
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at key
  have hsN := completeHom_zpow_mul_prod s N (k + 1)
  have hden : (∏ j ∈ range (k + 1), e j) *
      ∏ j ∈ range (k + 1), (e ((j : ℤ) + 1) - e (-((j : ℤ) + 1))) ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.2 fun j _ => Units.ne_zero _)
      (prod_ne_zero_iff.2 fun j _ => hne _ (by omega))
  have hA : (∏ j ∈ range (k + 1), qnum (s ^ 2) ((j : ℤ) + 1)) *
      ∏ _j ∈ range (k + 1), (e 1 - e (-1)) =
      (∏ j ∈ range (k + 1), e j) *
        ∏ j ∈ range (k + 1), (e ((j : ℤ) + 1) - e (-((j : ℤ) + 1))) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [hqn, add_sub_cancel_right]
  have hB : (∏ j ∈ range (k + 1), (δ + qnum (s ^ 2) j * e ((N : ℤ) + 1))) *
      ∏ _j ∈ range (k + 1), (e 1 - e (-1)) =
      (∏ j ∈ range (k + 1), e j) *
        ∏ j ∈ range (k + 1), (e ((N : ℤ) + j) - e (-((N : ℤ) + j))) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [hz] at hδ
    have hδ' : δ * (e 1 - e (-1)) = e (N : ℤ) - e (-(N : ℤ)) := hδ
    have a1 : e ((j : ℤ) - 1) * e ((N : ℤ) + 1) = e j * e N := by
      rw [← hadd, ← hadd]
      congr 1
      ring
    have a2 : e (-((N : ℤ) + j)) = e (-(N : ℤ)) * e (-(j : ℤ)) := by
      rw [← hadd]
      congr 1
      ring
    have a3 : e (j : ℤ) * e (-(j : ℤ)) = 1 := by rw [← hadd, add_neg_cancel, he0]
    rw [a2, hadd (N : ℤ) (j : ℤ)]
    linear_combination hδ' + e ((N : ℤ) + 1) * hqn (j : ℤ) + (e j - e (-(j : ℤ))) * a1 +
      (e (-(N : ℤ)) - e N) * a3
  refine mul_right_cancel₀ hden ?_
  rw [← hA, ← mul_assoc, key, hB, hA, ← mul_assoc, mul_comm _ (∏ j ∈ range (k + 1), e j),
    mul_assoc (∏ j ∈ range (k + 1), e j), ← hsN]

end ContentRep

end HeckeAlgebraB
