/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Functions that change by a unit

Let `A` be a flat algebra over `R` and `c` a unit of `A ⊗ A` with the cocycle property. The elements
`a` of `A` with `a ⊗ 1 = c (1 ⊗ a)` generate the unit ideal.

## Main results

* `Algebra.TensorProduct.span_twisted_eq_top`
-/

open TensorProduct

namespace Algebra.TensorProduct

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **The elements that change by a cocycle have no common zero.** -/
theorem span_twisted_eq_top [Module.Flat R A] {c : A ⊗[R] A} (hc : IsUnit c)
    (h : (includeLeft : A ⊗[R] A →ₐ[R] (A ⊗[R] A) ⊗[R] A) c *
      map (includeRight : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A) c =
        map (includeLeft : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A) c) :
    Ideal.span {a : A | a ⊗ₜ[R] 1 = c * 1 ⊗ₜ a} = ⊤ := by
  let φ : A →ₗ[R] A ⊗[R] A := (includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap -
    LinearMap.mulLeft R c ∘ₗ (includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap
  have h1 (x : A ⊗[R] A) : φ.rTensor A x = map (includeLeft : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A) x -
      (includeLeft : A ⊗[R] A →ₐ[R] (A ⊗[R] A) ⊗[R] A) c *
        map (includeRight : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A) x := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; ring
    | tmul a b => simp [φ]
  obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact A (LinearMap.exact_subtype_ker_map φ) c).1
    (by rw [h1, h, sub_self])
  have h2 (y : LinearMap.ker φ ⊗[R] A) : lmul' R ((LinearMap.ker φ).subtype.rTensor A y) ∈
      Ideal.span {a : A | a ⊗ₜ[R] 1 = c * 1 ⊗ₜ a} := by
    induction y with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | tmul a b => exact Ideal.mul_mem_right b _ (Ideal.subset_span (sub_eq_zero.1 a.2))
  have h3 : (lift (lmul' R) (AlgHom.id R A) fun _ _ => .all _ _).comp
      (map (includeLeft : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A)) = lmul' R := by ext <;> simp
  have h4 : (lift (lmul' R) (AlgHom.id R A) fun _ _ => .all _ _).comp
      (map (includeRight : A →ₐ[R] A ⊗[R] A) (AlgHom.id R A)) = lmul' R := by ext <;> simp
  have h5 := congrArg (lift (lmul' R) (AlgHom.id R A) fun _ _ => .all _ _) h
  have h6 := DFunLike.congr_fun h3 c
  have h7 := DFunLike.congr_fun h4 c
  simp only [AlgHom.comp_apply] at h6 h7
  rw [map_mul, h6, h7, includeLeft_apply, lift_tmul, map_one, mul_one] at h5
  have h8 := h2 y
  rw [hy, (hc.map (lmul' R)).mul_eq_left.1 h5] at h8
  exact (Ideal.eq_top_iff_one _).2 h8

end Algebra.TensorProduct
