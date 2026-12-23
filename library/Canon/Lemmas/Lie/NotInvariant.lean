import Canon.Lie.EnvelopingTensorPower
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# An element of the third tensor power of `U(𝔤𝔩₂)` that is not invariant

The element `E₀₁` of `𝔤𝔩₂` over `ℚ`, placed in the first factor of the third tensor power of the
enveloping algebra, does not commute with the diagonal copy of `E₁₀`.
-/

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace UniversalEnvelopingAlgebra

/-- For `𝔤𝔩₂` over `ℚ`, the element `E₀₁` in the first of three tensor factors is not invariant:
the representation on `ℚ²` in the first factor, and the trivial one in the two others, sends
its commutator with the diagonal of `E₁₀` to a nonzero matrix. -/
theorem legι_single_notMem_invariants :
    legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 (Matrix.single 0 1 1) ∉
      invariants ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 := by
  intro h
  rw [invariants, Subalgebra.mem_centralizer_iff] at h
  have h2 := h _ ⟨Matrix.single 1 0 1, rfl⟩
  let idHom : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ := LieHom.id
  let c : UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) →ₐ[ℚ]
      Matrix (Fin 2) (Fin 2) ℚ := lift ℚ 0
  let φ : Fin 3 → (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) →ₐ[ℚ]
      Matrix (Fin 2) (Fin 2) ℚ) := ![lift ℚ idHom, c, c]
  have hc : ∀ (a : UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (m : Matrix (Fin 2) (Fin 2) ℚ), Commute (c a) m := fun a m => by
    have : c = (Algebra.ofId ℚ (Matrix (Fin 2) (Fin 2) ℚ)).comp
        (lift ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ ℚ)) := by
      refine hom_ext (R := ℚ) (L := Matrix (Fin 2) (Fin 2) ℚ) ?_
      ext x
      simp [c]
    rw [this]
    exact Algebra.commute_algebraMap_left
      (lift ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ ℚ) a) m
  have hφ : Pairwise fun i j => ∀ a b, Commute (φ i a) (φ j b) := by
    intro i j hij a b
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact hc _ _
        | exact (hc _ _).symm
  have h3 := congrArg (PiTensorProduct.liftCommute φ hφ) h2
  simp only [diag, legSum_apply, Fin.sum_univ_three, map_add, map_mul, legι_apply,
    PiTensorProduct.liftCommute_single] at h3
  simp [φ, c, idHom] at h3
  have h4 := congrFun (congrFun h3 0) 0
  simp at h4

end UniversalEnvelopingAlgebra
