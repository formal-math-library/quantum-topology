import Canon.Hopf.MatrixCoefficient
import Canon.Lemmas.QuantumGroup.RankOneVectorRep

/-!
# The span of the coefficients of the tensor powers

The coefficients of the subrepresentations of the tensor powers of a matrix representation span
the same space as the entries of the tensor powers, and lie in the restricted dual.

## Main results

* `Bialgebra.tensorPowerCoefficientSpan_eq_span_entries`.
* `Bialgebra.tensorPowerCoefficientSpan_le_restrictedDual`.
-/

open Bialgebra.FRT

universe u v

namespace Bialgebra

variable {k : Type u} [Field k] {U : Type v} [Ring U] [Bialgebra k U]
  {ι : Type} [Fintype ι] [DecidableEq ι] (π : U →ₐ[k] Matrix ι ι k)

/-- The coefficients of the subrepresentations span the same space as the entries. -/
theorem tensorPowerCoefficientSpan_eq_span_entries :
    tensorPowerCoefficientSpan π = Submodule.span k {f | ∃ (a : ℕ) (I J : Fin a → ι),
      f = Matrix.entryLinearMap k k I J ∘ₗ (wordRep π a).toLinearMap} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro f ⟨m, W, hW, w, φ, hf⟩
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    have e : f = ∑ I, ∑ J, (ψ (Pi.single I 1) * (w : (Fin m → ι) → k) J) •
        (Matrix.entryLinearMap k k I J ∘ₗ (wordRep π m).toLinearMap) := by
      refine LinearMap.ext fun x => ?_
      rw [hf x]
      have h := LinearMap.congr_fun hψ ⟨(wordRep π m x).mulVec w, hW x w w.2⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
      rw [← h]
      change ψ ((wordRep π m x).mulVec w) = _
      rw [pi_eq_sum_univ' ((wordRep π m x).mulVec w), map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply, smul_eq_mul, map_smul,
        Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun J _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, I, J, rfl⟩)
  · rintro f ⟨m, I, J, rfl⟩
    exact Submodule.subset_span ⟨m, ⊤, fun _ _ _ => Submodule.mem_top, ⟨Pi.single J 1, trivial⟩,
      LinearMap.proj I ∘ₗ Submodule.subtype ⊤, fun x => by simp⟩

/-- The coefficients of the tensor powers lie in the restricted dual. -/
theorem tensorPowerCoefficientSpan_le_restrictedDual :
    tensorPowerCoefficientSpan π ≤ Algebra.restrictedDual k U := by
  rw [tensorPowerCoefficientSpan_eq_span_entries, Submodule.span_le]
  rintro f ⟨a, I, J, rfl⟩
  exact Algebra.comp_mem_restrictedDual _ _

end Bialgebra
