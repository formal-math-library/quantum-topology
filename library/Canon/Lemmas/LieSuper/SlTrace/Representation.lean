/-
Irreducible representations of the special linear Lie algebra of given highest weights.
-/
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots

/-!
# Irreducible representations of given highest weight

## Main results

* `LieAlgebra.Basis.exists_irreducible_highest`: for natural numbers at the simple coroots an
  irreducible matrix representation with a highest weight vector of that weight.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Basis

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (b : Basis ι H)

/-- **An irreducible representation of every highest weight**: for natural numbers `a` at the
simple coroots a representation by matrices without invariant subspaces and with a vector that
the `e i` kill and on which the `h i` act by the `a i`. -/
theorem exists_irreducible_highest [IsKilling ℂ L] [DecidableEq ι] (a : ι → ℕ) :
    ∃ (k : ℕ) (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ), v ≠ 0 ∧
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ i, (ρ (b.e i)).mulVec v = 0) ∧ ∀ i, (ρ (b.h i)).mulVec v = (a i : ℂ) • v := by
  let := b.isCartanSubalgebra
  obtain ⟨μ, hμ⟩ := b.exists_dual fun i => (a i : ℂ)
  have hdom : LieAlgebra.IsKilling.IsDominantWeight H b.base μ :=
    LieAlgebra.IsKilling.isDominantWeight_of_forall_mem_support b.base fun α hα => by
      obtain ⟨j, hj⟩ := b.baseSupportEquiv.surjective ⟨α, hα⟩
      have h := b.coroot_eq_h' j
      rw [hj] at h
      exact ⟨a j, by rw [h, hμ]⟩
  obtain ⟨k, ρ, -, hρ, hirr, v, hv, hn, hwt⟩ :=
    LieAlgebra.IsKilling.exists_irreducible_highest_matrix H hdom
  refine ⟨k, ρ, v, hv, hρ, hirr, fun i => ?_, fun i => ?_⟩
  · refine hn (b.baseSupportEquiv i : H.root) (b.base.isPos_of_mem_support (b.baseSupportEquiv i).2)
      (b.e i) ?_
    refine LieModule.weightSpace_le_genWeightSpace L _
      ((LieModule.mem_weightSpace _ _).2 fun x => ?_)
    exact (b.baseSupp_apply_smul_e i x).symm
  · rw [show b.h i = ((b.h' i : H) : L) from rfl, hwt, hμ]

end LieAlgebra.Basis
