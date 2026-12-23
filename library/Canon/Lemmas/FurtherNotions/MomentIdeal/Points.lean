import Canon.ChainFactorization.HamiltonianReduction
import Canon.Lemmas.FurtherTheory.CharacterVariety.SLTwoTuples

/-!
# The points that kill the ideal of the moment map

A map of algebras kills the ideal of the moment map exactly when it takes the boundary matrices to
`1`.  At `q = 1` a tuple of matrices in `SL₂` is a point of the moduli algebra, and this point kills
the ideal exactly when the tuple is a representation of the fundamental group of the closed surface.

## Main results

* `FurtherNotions.momentIdeal_le_ker_iff`: the maps that kill the ideal.
* `FurtherNotions.exists_slTwoPoint_momentIdeal_iff`: the tuples that do.
-/

open TensorProduct QuantumGroup ChainFactorization FurtherTheory
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- A map of algebras kills the ideal of the moment map exactly when it takes the boundary matrices
to `1`. -/
theorem momentIdeal_le_ker_iff {B : Type*} [Ring B] [Algebra ℂ B] (φ : moduliAlgebra D g →ₐ[ℂ] B) :
    momentIdeal D g ≤ RingHom.ker φ ↔ ∀ V : FreeLusztigRep G ℂ q,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (momentMatrix D g V) = 1 := by
  have h : ∀ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      φ (entriesOf (momentMatrix D g V - 1) ξ) =
        entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (momentMatrix D g V) - 1) ξ :=
    fun V ξ => by rw [← entriesOf_map, map_sub, map_one]
  refine ⟨fun hφ V => sub_eq_zero.1 (eq_of_entriesOf fun ξ => ?_), fun hφ => Ideal.span_le.2 ?_⟩
  · rw [← h, map_zero]
    exact hφ (Ideal.subset_span ⟨V, ξ, rfl⟩)
  · rintro _ ⟨V, ξ, rfl⟩
    exact (h V ξ).trans (by rw [hφ, sub_self, map_zero, LinearMap.zero_apply])

/-- At `q = 1` a tuple `A i`, `B i` of matrices in `SL₂` is a point of the moduli algebra.  It kills
the ideal of the moment map exactly when the product of the commutators is `1`. -/
theorem exists_slTwoPoint_momentIdeal_iff (A B : Fin g → SL(2, ℂ)) :
    ∃ φ : moduliAlgebra slTwoClassical g →ₐ[ℂ] ℂ,
      (∀ i, (show Module.End ℂ (Fin 2 → ℂ) from
        matrixValue φ (loopMatrix slTwoClassical g (.a i) slTwoVector)) = Matrix.toLin' (A i).1) ∧
      (∀ i, (show Module.End ℂ (Fin 2 → ℂ) from
        matrixValue φ (loopMatrix slTwoClassical g (.b i) slTwoVector)) = Matrix.toLin' (B i).1) ∧
      (momentIdeal slTwoClassical g ≤ RingHom.ker φ ↔
        (List.ofFn fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod = 1) := by
  obtain ⟨φ, hA, hB, h⟩ := exists_slTwoPoint_vector A B
  refine ⟨φ, hA, hB, (momentIdeal_le_ker_iff φ).trans (Iff.trans ?_ h)⟩
  refine forall_congr' fun V => ?_
  rw [matrixValue, AlgHom.comp_apply]
  exact (map_eq_one_iff (Algebra.TensorProduct.rid ℂ ℂ _) (AlgEquiv.injective _)).symm

end FurtherNotions

end
