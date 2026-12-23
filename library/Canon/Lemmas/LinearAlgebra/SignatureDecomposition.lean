/-
The signature of a quadratic form from a decomposition modulo its radical.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature from a decomposition

When a finite-dimensional space is the sum of a positive definite subspace, a negative definite
subspace and vectors orthogonal to everything, the dimensions of the two subspaces are the
indices of the form.

## Main results

* `QuadraticForm.sigPos_eq_finrank_of_decomposition`
* `QuadraticForm.sigNeg_eq_finrank_of_decomposition`
-/

open Module

namespace QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V}
  {P N : Submodule ℝ V}

/-- **The positive index is the dimension of a positive definite part** of a decomposition modulo
vectors orthogonal to everything. -/
theorem sigPos_eq_finrank_of_decomposition (hP : ∀ x ∈ P, x ≠ 0 → 0 < Q x)
    (hN : ∀ x ∈ N, x ≠ 0 → Q x < 0)
    (h : ∀ x, ∃ a ∈ P, ∃ b ∈ N, ∀ y, QuadraticMap.polar Q (x - a - b) y = 0) :
    sigPos Q = finrank ℝ P := by
  refine le_antisymm ?_ (le_sigPos_of_posDef Q fun x hx => hP x.1 x.2 fun h0 => hx (Subtype.ext h0))
  set W : Submodule ℝ V := N ⊔ LinearMap.ker (QuadraticMap.polarBilin Q)
  have hW : ∀ x ∈ W, Q x ≤ 0 := by
    intro x hx
    obtain ⟨u, hu, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
    have h1 : ∀ y, QuadraticMap.polar Q r y = 0 := fun y =>
      LinearMap.congr_fun (LinearMap.mem_ker.1 hr) y
    have h2 := h1 r
    rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h2
    rw [QuadraticMap.map_add (⇑Q) u r, QuadraticMap.polar_comm (⇑Q) u r, h1 u]
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [QuadraticMap.map_zero]
      linarith
    · linarith [hN u hu hu0]
  have htop : P ⊔ W = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨a, ha, b, hb, hr⟩ := h x
    have hmem : x - a ∈ W := by
      rw [show x - a = b + (x - a - b) by abel]
      exact Submodule.add_mem_sup hb (LinearMap.mem_ker.2 (LinearMap.ext hr))
    rw [show x = a + (x - a) by abel]
    exact Submodule.add_mem_sup ha hmem
  have h1 := sigPos_add_finrank_le_of_nonpos hW
  have h2 := Submodule.finrank_add_le_finrank_add_finrank P W
  rw [htop, finrank_top] at h2
  omega

/-- **The negative index is the dimension of a negative definite part** of a decomposition modulo
vectors orthogonal to everything. -/
theorem sigNeg_eq_finrank_of_decomposition (hP : ∀ x ∈ P, x ≠ 0 → 0 < Q x)
    (hN : ∀ x ∈ N, x ≠ 0 → Q x < 0)
    (h : ∀ x, ∃ a ∈ P, ∃ b ∈ N, ∀ y, QuadraticMap.polar Q (x - a - b) y = 0) :
    sigNeg Q = finrank ℝ N := by
  rw [← sigPos_neg]
  refine sigPos_eq_finrank_of_decomposition (P := N) (N := P) (fun x hx hx0 => ?_)
    (fun x hx hx0 => ?_) fun x => ?_
  · simpa using hN x hx hx0
  · simpa using hP x hx hx0
  · obtain ⟨a, ha, b, hb, hr⟩ := h x
    refine ⟨b, hb, a, ha, fun y => ?_⟩
    have := hr y
    rw [sub_right_comm] at this
    simp only [QuadraticMap.polar, neg_apply] at this ⊢
    linarith

end QuadraticForm
