/-
A criterion for the vanishing of a Maslov index.
-/
import Canon.LinearAlgebra.MaslovIndex

/-!
# Vanishing of the Maslov index

When the first component of every pair of the domain lies in the middle subspace and that is
isotropic, the form of the Maslov index is zero, so the index is.

## Main results

* `LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem`
-/

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The index vanishes when a class of the first subspace that differs from one of the third by
one of the isotropic middle subspace lies in the middle one. -/
theorem maslovIndexB_eq_zero_of_forall_mem (B : LinearMap.BilinForm ℝ V) {L₁ L L₃ : Submodule ℝ V}
    (hL : ∀ a ∈ L, ∀ b ∈ L, B a b = 0) (h : ∀ x ∈ L₁, ∀ y ∈ L, x + y ∈ L₃ → x ∈ L) :
    B.maslovIndexB L₁ L L₃ = 0 := by
  have h0 : maslovForm B L₁ L L₃ = 0 := by
    ext x
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
    have hx' : x₁ ∈ L₁ ∧ x₂ ∈ L ∧ x₁ + x₂ ∈ L₃ := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hx
    have := hL x₂ hx'.2.1 (x₁ + x₂) (L.add_mem (h x₁ hx'.1 x₂ hx'.2.1 hx'.2.2) hx'.2.1)
    simpa [maslovForm] using this
  have hneg : -(0 : QuadraticForm ℝ (maslovDomain L₁ L L₃)) = 0 := by
    ext x
    simp
  have h1 : sigNeg (0 : QuadraticForm ℝ (maslovDomain L₁ L L₃)) =
      sigPos (0 : QuadraticForm ℝ (maslovDomain L₁ L L₃)) := by
    rw [← sigPos_neg, hneg]
  rw [maslovIndexB, h0, h1, sub_self]

end LinearMap.BilinForm

end
