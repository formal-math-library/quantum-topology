/-
Symmetric matrices that satisfy with the twists the relation of the modular group.
-/
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Ring

/-!
# Modular matrices with the same twists

Let `θ` and `d` be functions on a finite set of labels, the twists and the dimensions.  A symmetric
matrix `S` with the row `d` at the vacuum that satisfies `θ S θ S θ = G • S` for the Gauss sum
`G = ∑ x, θ x * d x ^ 2` is called modular.  An entry of `S` is known as soon as the product of its
two labels is known, and the same matrix diagonalised by two modular matrices gives linear relations
between the differences of their rows.

## Main results

* `FurtherNotions.FusionRing.IsModular.apply_eq`: an entry from a product of labels.
* `FurtherNotions.FusionRing.IsModular.sum_inv_twist_mul_sub_eq_zero`: the relation with the twists.
-/

namespace FurtherNotions.FusionRing

open Matrix

variable {Λ : Type*} [Fintype Λ]

/-- A symmetric matrix with the row `d` at the label `o` that satisfies with the twists `θ` the
relation of the modular group. -/
structure IsModular (o : Λ) (θ d : Λ → ℂ) (S : Matrix Λ Λ ℂ) : Prop where
  comm (x y : Λ) : S x y = S y x
  row (x : Λ) : S o x = d x
  twist (x y : Λ) : θ x * (∑ z, S x z * θ z * S z y) * θ y = (∑ z, θ z * d z ^ 2) * S x y

namespace IsModular

variable {o : Λ} {θ d : Λ → ℂ} {S S' : Matrix Λ Λ ℂ}

/-- The scalar of the relation is the Gauss sum of the twists and the dimensions. -/
theorem of_twist (comm : ∀ x y, S x y = S y x) (row : ∀ x, S o x = d x) (ho : θ o = 1)
    (hd : d o = 1) {c : ℂ} (h : ∀ x y, θ x * (∑ z, S x z * θ z * S z y) * θ y = c * S x y) :
    IsModular o θ d S := by
  have hc : ∑ z, θ z * d z ^ 2 = c := by
    have h1 := h o o
    rw [ho, one_mul, mul_one, row, hd, mul_one] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun z _ => by rw [comm z o, row]; ring
  exact ⟨comm, row, fun x y => by rw [hc, h]⟩

/-- A bijection of the labels carries modular matrices to modular matrices. -/
theorem comp_equiv {Λ' : Type*} [Fintype Λ'] (e : Λ' ≃ Λ) {o' : Λ'} (ho : e o' = o)
    (hS : IsModular o θ d S) :
    IsModular o' (fun x => θ (e x)) (fun x => d (e x)) fun x y => S (e x) (e y) where
  comm x y := hS.comm _ _
  row x := by rw [ho, hS.row]
  twist x y := by
    rw [e.sum_comp fun z => S (e x) z * θ z * S z (e y), e.sum_comp fun z => θ z * d z ^ 2]
    exact hS.twist _ _

variable (hS : IsModular o θ d S) (hS' : IsModular o θ d S') (hθ : ∀ x, θ x ≠ 0)
  (hG : ∑ z, θ z * d z ^ 2 ≠ 0)

include hS hθ hG

/-- **An entry of a modular matrix**, when the product of its labels is known. -/
theorem apply_eq (ho : θ o = 1) {a x : Λ} {n : Λ → ℂ}
    (h : ∀ y, (∑ w, n w * S w y) * d y = S a y * S x y) :
    S a x = θ a * θ x * ∑ w, n w * (θ w)⁻¹ * d w := by
  set G := ∑ z, θ z * d z ^ 2
  have h1 (w : Λ) : G * ((θ w)⁻¹ * d w) = ∑ z, S w z * θ z * d z := by
    have h2 : θ w * (∑ z, S w z * θ z * S z o) * θ o = G * S w o := hS.twist w o
    rw [ho, mul_one, hS.comm w o, hS.row] at h2
    rw [mul_left_comm, ← h2, inv_mul_cancel_left₀ (hθ w)]
    exact Finset.sum_congr rfl fun z _ => by rw [hS.comm z o, hS.row]
  refine mul_left_cancel₀ hG ?_
  calc G * S a x = θ a * θ x * ∑ z, (S a z * S x z) * θ z := by
        rw [← hS.twist a x, mul_right_comm]
        exact congrArg _ (Finset.sum_congr rfl fun z _ => by rw [hS.comm z x]; ring)
    _ = θ a * θ x * ∑ w, n w * ∑ z, S w z * θ z * d z := by
        simp only [← h, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring
    _ = G * (θ a * θ x * ∑ w, n w * (θ w)⁻¹ * d w) := by
        simp only [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

/-- A matrix diagonalised by a modular matrix, and the twists. -/
theorem sum_mul_inv_twist_mul {M : Matrix Λ Λ ℂ} {e : Λ → ℂ}
    (h : ∀ x y, ∑ w, M x w * S w y = e y * S x y) (x y : Λ) :
    ∑ w, (θ w)⁻¹ * M x w * S w y = (θ x)⁻¹ * θ y * ∑ w, (θ w)⁻¹ * M y w * S x w := by
  set G := ∑ z, θ z * d z ^ 2
  have h1 (x y : Λ) : G * ((θ x)⁻¹ * S x y) = θ y * ∑ z, S x z * θ z * S z y := by
    have h2 : θ x * (∑ z, S x z * θ z * S z y) * θ y = G * S x y := hS.twist x y
    rw [mul_left_comm, ← h2, mul_assoc, inv_mul_cancel_left₀ (hθ x), mul_comm]
  refine mul_left_cancel₀ hG ?_
  calc G * ∑ w, (θ w)⁻¹ * M x w * S w y = ∑ w, M x w * (G * ((θ w)⁻¹ * S w y)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ = θ y * ∑ z, (∑ w, M x w * S w z) * θ z * S z y := by
        simp only [h1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring
    _ = θ y * ∑ z, S x z * θ z * ∑ w, M y w * S w z := by
        refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
        rw [h, h, hS.comm z y]
        ring
    _ = θ y * ∑ w, M y w * ((θ w)⁻¹ * (G * ((θ x)⁻¹ * S x w))) := by
        simp only [h1, inv_mul_cancel_left₀ (hθ _), Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by
          rw [hS.comm w z]
          ring
    _ = G * ((θ x)⁻¹ * θ y * ∑ w, (θ w)⁻¹ * M y w * S x w) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

include hS' in
/-- **The relation with the twists** between the rows of two modular matrices that diagonalise the
same matrix and have a row in common. -/
theorem sum_inv_twist_mul_sub_eq_zero {M : Matrix Λ Λ ℂ} {e e' : Λ → ℂ}
    (h : ∀ x y, ∑ w, M x w * S w y = e y * S x y) (h' : ∀ x y, ∑ w, M x w * S' w y = e' y * S' x y)
    {x : Λ} (hx : ∀ y, S x y = S' x y) (y : Λ) :
    ∑ w, (θ w)⁻¹ * M x w * (S w y - S' w y) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, hS.sum_mul_inv_twist_mul hθ hG h,
    hS'.sum_mul_inv_twist_mul hθ hG h', hx, sub_self]

end IsModular

end FurtherNotions.FusionRing
