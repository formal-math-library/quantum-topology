/-
The kernel of an operator with two terms whose densities are linked.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Linked terms

Let `D` be a bijective linear map and let `K 0` and `K 1` be linear maps.  Assume that the solution
`u` of `D u = K 0 w + K 1 w'` sees through the one term only the total density of the other.  Then
the sum `D + a K 0 + b K 1` has a kernel only for the numbers `a` and `b` on one hyperbola, and
there the kernel has dimension one.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.IsLinked.injective`,
  `FurtherNotions.InstantonFloer.LinkedTubes.IsLinked.finrank_ker`: the kernels.
-/

open Module

namespace FurtherNotions.InstantonFloer.LinkedTubes

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Two terms `K` are linked by the inverse of `D`, if a solution of `D u = K 0 w + K 1 w'` sees
through each term only the total density `δ` of the other. -/
structure IsLinked (D : End ℝ X) (K : Fin 2 → End ℝ X) (δ : Fin 2 → X →ₗ[ℝ] ℝ) (e : Fin 2 → X)
    (c : ℝ) : Prop where
  bijective : Function.Bijective D
  exists_eq (k : Fin 2) : ∃ w, K k w = e k ∧ δ k w = 1
  eq_of_eq {u : X} {w : Fin 2 → X} (h : D u = ∑ k, K k (w k)) (k : Fin 2) :
    K k u = (c * δ (k + 1) (w (k + 1))) • e k ∧ δ k u = c * δ (k + 1) (w (k + 1))

namespace IsLinked

variable {D : End ℝ X} {K : Fin 2 → End ℝ X} {δ : Fin 2 → X →ₗ[ℝ] ℝ} {e : Fin 2 → X} {c : ℝ}
  (h : IsLinked D K δ e c) (a : Fin 2 → ℝ)
include h

/-- An element of the kernel. -/
private theorem eq_of_mem_ker {u : X} (hu : (D + ∑ k, a k • K k) u = 0) (k : Fin 2) :
    K k u = -(c * a (k + 1) * δ (k + 1) u) • e k ∧ δ k u = -(c * a (k + 1) * δ (k + 1) u) := by
  have h1 : D u = ∑ k, K k (-a k • u) := by
    simpa [LinearMap.sum_apply, add_eq_zero_iff_eq_neg] using hu
  obtain ⟨h2, h3⟩ := h.eq_of_eq h1 k
  rw [map_smul, smul_eq_mul, show c * (-a (k + 1) * δ (k + 1) u) =
    -(c * a (k + 1) * δ (k + 1) u) by ring] at h2 h3
  exact ⟨h2, h3⟩

/-- An element of the kernel whose density on the first term vanishes. -/
private theorem eq_zero_of_mem_ker {u : X} (hu : (D + ∑ k, a k • K k) u = 0) (h0 : δ 0 u = 0) :
    u = 0 := by
  obtain ⟨h1, -⟩ := h.eq_of_mem_ker a hu 0
  obtain ⟨h2, h3⟩ := h.eq_of_mem_ker a hu 1
  simp only [show (1 : Fin 2) + 1 = 0 from rfl, show (0 : Fin 2) + 1 = 1 from rfl, h0, mul_zero,
    neg_zero, zero_smul] at h1 h2 h3
  rw [h3, mul_zero, neg_zero, zero_smul] at h1
  refine (map_eq_zero_iff D h.bijective.1).1 ?_
  simpa [LinearMap.sum_apply, Fin.sum_univ_two, h1, h2] using hu

/-- **Off the hyperbola** there is no kernel. -/
theorem injective (ha : c ^ 2 * (a 0 * a 1) ≠ 1) : Function.Injective (D + ∑ k, a k • K k) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => h.eq_zero_of_mem_ker a hu ?_
  obtain ⟨-, h1⟩ := h.eq_of_mem_ker a hu 0
  obtain ⟨-, h2⟩ := h.eq_of_mem_ker a hu 1
  simp only [show (1 : Fin 2) + 1 = 0 from rfl, show (0 : Fin 2) + 1 = 1 from rfl] at h1 h2
  rw [h2] at h1
  exact (mul_eq_zero.1 (show (c ^ 2 * (a 0 * a 1) - 1) * δ 0 u = 0 by linear_combination -h1)
    ).resolve_left (sub_ne_zero.2 ha)

/-- **On the hyperbola** the kernel has dimension one. -/
theorem finrank_ker (ha : c ^ 2 * (a 0 * a 1) = 1) :
    finrank ℝ (LinearMap.ker (D + ∑ k, a k • K k)) = 1 := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at ha
  obtain ⟨w₀, h0, h0'⟩ := h.exists_eq 0
  obtain ⟨w₁, h1, h1'⟩ := h.exists_eq 1
  obtain ⟨u, hu⟩ := h.bijective.2 (K 1 w₁ - (c * a 0) • K 0 w₀)
  have h2 : D u = ∑ k, K k ((![-(c * a 0) • w₀, w₁] : Fin 2 → X) k) := by
    rw [hu, Fin.sum_univ_two]
    simp
    abel
  obtain ⟨h3, h4⟩ := h.eq_of_eq h2 0
  obtain ⟨h5, -⟩ := h.eq_of_eq h2 1
  simp only [show (1 : Fin 2) + 1 = 0 from rfl, show (0 : Fin 2) + 1 = 1 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, h1', mul_one, map_smul, h0', smul_eq_mul] at h3 h4 h5
  have h6 : (D + ∑ k, a k • K k) u = 0 := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Fin.sum_univ_two, hu, h3, h5, h0, h1]
    have h7 : (1 - c ^ 2 * (a 0 * a 1)) • e 1 = 0 := by rw [ha, sub_self, zero_smul]
    linear_combination (norm := module) h7
  refine finrank_eq_one (⟨u, h6⟩ : LinearMap.ker (D + ∑ k, a k • K k)) (fun h7 => hc ?_) fun v => ?_
  · have h8 : u = 0 := congrArg Subtype.val h7
    rw [← h4, h8, map_zero]
  · refine ⟨δ 0 v.1 / c, Subtype.ext ?_⟩
    refine sub_eq_zero.1 (h.eq_zero_of_mem_ker a (u := (δ 0 v.1 / c) • u - v.1) ?_ ?_)
    · rw [map_sub, map_smul, h6, LinearMap.mem_ker.1 v.2, smul_zero, sub_zero]
    · rw [map_sub, map_smul, h4, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]

end IsLinked

end FurtherNotions.InstantonFloer.LinkedTubes
