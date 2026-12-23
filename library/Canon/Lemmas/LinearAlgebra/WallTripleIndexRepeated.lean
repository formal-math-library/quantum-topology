/-
Wall's triple index of a triple of subspaces in which a subspace is repeated.
-/
import Canon.LinearAlgebra.WallTripleIndex

/-!
# Wall's triple index of a triple with a repeated subspace

Wall's triple index `σ(A, B, C)` is the signature of a form on the quotient
`U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))`.  When two of the three subspaces agree this quotient
is zero, and so is the triple index.

## Main results

* `LinearMap.BilinForm.wallTripleIndex_eq_zero_of_le`: the triple index vanishes when
  `A ∩ (B + C)` is contained in `(A ∩ B) + (A ∩ C)`.
* `LinearMap.BilinForm.wallTripleIndex_self_left`, `LinearMap.BilinForm.wallTripleIndex_self_right`,
  `LinearMap.BilinForm.wallTripleIndex_self_outer`: `σ(A, A, C) = 0`, `σ(A, B, B) = 0` and
  `σ(A, B, A) = 0`.
-/

open QuadraticMap

namespace LinearMap.BilinForm

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ω : LinearMap.BilinForm ℝ W}
  {A B C : Submodule ℝ W}

/-- Wall's triple index vanishes when the quotient `(A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))` is
zero, that is when `A ∩ (B + C)` is contained in `(A ∩ B) + (A ∩ C)`. -/
theorem wallTripleIndex_eq_zero_of_le (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0)
    (h : A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C)) : wallTripleIndex ω hA hB hC = 0 := by
  have hs : Subsingleton (WallQuotient A B C) := by
    refine ⟨fun u v => ?_⟩
    induction u using Submodule.Quotient.induction_on with
    | H a =>
      induction v using Submodule.Quotient.induction_on with
      | H a' =>
        refine (Submodule.Quotient.eq _).2 ?_
        exact h ((A ⊓ (B ⊔ C)).sub_mem a.2 a'.2)
  have h₁ := sigPos_le_finrank (wallForm ω hA hB hC).toQuadraticMap
  have h₂ := sigPos_le_finrank (-(wallForm ω hA hB hC).toQuadraticMap)
  rw [sigPos_neg] at h₂
  rw [Module.finrank_zero_of_subsingleton] at h₁ h₂
  rw [wallTripleIndex]
  omega

/-- `σ(A, A, C) = 0`. -/
theorem wallTripleIndex_self_left (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) : wallTripleIndex ω hA hA hC = 0 :=
  wallTripleIndex_eq_zero_of_le hA hA hC fun _ hx => Submodule.mem_sup_left ⟨hx.1, hx.1⟩

/-- `σ(A, B, B) = 0`. -/
theorem wallTripleIndex_self_right (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) : wallTripleIndex ω hA hB hB = 0 :=
  wallTripleIndex_eq_zero_of_le hA hB hB fun _ hx =>
    Submodule.mem_sup_left ⟨hx.1, by simpa using hx.2⟩

/-- `σ(A, B, A) = 0`. -/
theorem wallTripleIndex_self_outer (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) : wallTripleIndex ω hA hB hA = 0 :=
  wallTripleIndex_eq_zero_of_le hA hB hA fun _ hx => Submodule.mem_sup_right ⟨hx.1, hx.1⟩

end LinearMap.BilinForm
