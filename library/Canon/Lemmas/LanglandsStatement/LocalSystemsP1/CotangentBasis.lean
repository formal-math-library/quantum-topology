import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LieCoordinates
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.FiniteType

/-!
# A basis of the cotangent space at the unit

The Hopf algebra of an affine group of finite type over a field has a finite dimensional cotangent
space at the unit.

## Main result

* `LanglandsStatement.ProjectiveLine.exists_basis_cotangent`
-/

universe u

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The cotangent space at the unit of a group of finite type has a finite basis. -/
theorem exists_basis_cotangent (hH : Algebra.FiniteType k H) :
    ∃ d, Nonempty (Module.Basis (Fin d) k (counitKernel k H).Cotangent) := by
  have := hH
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Module.Finite H (counitKernel k H).Cotangent :=
    Module.Finite.of_surjective (counitKernel k H).toCotangent (Ideal.toCotangent_surjective _)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := H) (M := (counitKernel k H).Cotangent)
  have : Module.Finite k (counitKernel k H).Cotangent := by
    refine Module.Finite.of_surjective (Fintype.linearCombination k v) fun x => ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun H).1
      (hv ▸ Submodule.mem_top (x := x))
    refine ⟨fun i => Bialgebra.counitAlgHom k H (c i), ?_⟩
    rw [Fintype.linearCombination_apply, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨y, hy⟩ := (counitKernel k H).toCotangent_surjective (v i)
    rw [← hy, ← IsScalarTower.algebraMap_smul H, ← map_smul, ← map_smul]
    refine (counitKernel k H).toCotangent_eq.2 ?_
    refine (congrArg (· ∈ counitKernel k H ^ 2) ?_).mpr (Ideal.neg_mem_iff _ |>.2
      (pow_two (counitKernel k H) ▸
        Ideal.mul_mem_mul (sub_counit_mem_counitKernel (c i)) y.2))
    simp [Bialgebra.counitAlgHom_apply, Algebra.smul_def]
    ring
  exact ⟨_, ⟨Module.finBasis k _⟩⟩

end LanglandsStatement.ProjectiveLine
