import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# An operator between two idempotents is a scalar

The linear form of the argument of error correction. On a subspace whose image under an
idempotent `P` is one line, kept by the operator `X`, the product `P X P` is a multiple of `P`;
the vectors with this property are kept by operators that commute with `P` and with `X`.

## Main results

* `LatticeConjectures.exists_scalar_of_line`: the scalar on the subspace.
* `LatticeConjectures.scalarPart`: where `P X P` is that multiple of `P`, with its stability.
-/

namespace LatticeConjectures

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- If `P` maps a subspace to the multiples of one of its fixed vectors in the subspace and `X`
keeps the subspace, then `P X P` is a multiple of `P` there. -/
theorem exists_scalar_of_line {P X : E →ₗ[ℂ] E} {U : Submodule ℂ E} {Ω : E}
    (hline : ∀ u ∈ U, ∃ α : ℂ, P u = α • Ω) (hΩ : Ω ∈ U) (hX : ∀ u ∈ U, X u ∈ U) :
    ∃ c : ℂ, ∀ u ∈ U, P (X (P u)) = c • P u := by
  obtain ⟨c, hc⟩ := hline (X Ω) (hX Ω hΩ)
  refine ⟨c, fun u hu => ?_⟩
  obtain ⟨α, hα⟩ := hline u hu
  rw [hα, map_smul, map_smul, hc, smul_comm]

/-- The vectors on which `P X P` is `c` times `P`. -/
def scalarPart (P X : E →ₗ[ℂ] E) (c : ℂ) : Submodule ℂ E :=
  LinearMap.ker (P ∘ₗ X ∘ₗ P - c • P)

/-- The vectors on which `P X P` is `c` times `P`, by their equation. -/
theorem mem_scalarPart {P X : E →ₗ[ℂ] E} {c : ℂ} {v : E} :
    v ∈ scalarPart P X c ↔ P (X (P v)) = c • P v := by
  simp [scalarPart, sub_eq_zero]

/-- The scalar part is stable under an operator that commutes with `P` and `X`. -/
theorem apply_mem_scalarPart {P X S : E →ₗ[ℂ] E} {c : ℂ} (hP : ∀ v, P (S v) = S (P v))
    (hX : ∀ v, X (S v) = S (X v)) {v : E} (hv : v ∈ scalarPart P X c) :
    S v ∈ scalarPart P X c := by
  rw [mem_scalarPart] at hv ⊢
  rw [hP, hX, hP, hv, map_smul]

end LatticeConjectures
