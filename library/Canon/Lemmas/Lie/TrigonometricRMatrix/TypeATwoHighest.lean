/-
The highest root in type `A₂`.
-/
import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRoot
import Canon.Lemmas.Lie.TypeATwoRoots
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The highest root in type `A₂`

The sum of the two simple roots has the greatest height: adding a simple root `α` to it would give
a root whose reflection in `α` is the difference of the two simple roots.

## Main results

* `LieAlgebra.TypeATwo.forall_height_le`: the sum of the simple roots is the highest root.
-/

noncomputable section

open LieModule Module
open LieAlgebra.IsKilling

namespace LieAlgebra.TypeATwo

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {bas : LieAlgebra.Basis (Fin 2) H}

/-- The sum of the simple roots of type `A₂` has the greatest height. -/
theorem forall_height_le (hA : bas.A = !![2, -1; -1, 2]) {θ : H.root}
    (hθ : (rootSystem H).root θ = bas.baseSupp 0 + bas.baseSupp 1) (β : H.root) :
    bas.base.height β ≤ bas.base.height θ := by
  classical
  let r : Fin 2 → H.root := fun k => (bas.baseSupportEquiv k).1
  have hr : ∀ k, (rootSystem H).root (r k) = bas.baseSupp k := bas.coe_baseSupportEquiv_apply
  have hmax : ∀ (i : bas.base.support) (δ : H.root),
      (rootSystem H).root δ ≠ (rootSystem H).root θ + (rootSystem H).root i.1 := by
    intro i δ hδ
    obtain ⟨k, rfl⟩ := bas.baseSupportEquiv.surjective i
    change _ = _ + (rootSystem H).root (r k) at hδ
    rw [hθ, hr] at hδ
    have hv : (bas.baseSupp 0 + bas.baseSupp 1 + bas.baseSupp k) (bas.h' k) = 3 := by
      fin_cases k <;> simp [LieAlgebra.Basis.baseSupp_apply_h', hA] <;> norm_num
    have hσ : (rootSystem H).root ((rootSystem H).reflectionPerm (r k) δ) =
        bas.baseSupp (1 - k) - bas.baseSupp k := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply, hδ]
      rw [show (rootSystem H).coroot' (r k) (bas.baseSupp 0 + bas.baseSupp 1 + bas.baseSupp k) =
        (bas.baseSupp 0 + bas.baseSupp 1 + bas.baseSupp k) ((rootSystem H).coroot (r k)) from rfl,
        show (rootSystem H).coroot (r k) = bas.h' k from
          (rootSystem_coroot_apply H (r k)).trans (bas.coroot_eq_h' k), hv, hr]
      fin_cases k <;> simp <;> module
    refine bas.base.sub_notMem_range_root (bas.baseSupportEquiv (1 - k)).2
      (bas.baseSupportEquiv k).2 ⟨_, hσ.trans ?_⟩
    rw [← hr, ← hr]
  rw [height_eq_sum_rootCoef bas.base β, height_eq_sum_rootCoef bas.base θ]
  refine Finset.sum_le_sum fun γ _ => rootCoef_le_of_maximal hmax ?_ β γ
  rw [RootPairing.Base.isPos_iff, height_of_root_add bas hθ]
  norm_num

end LieAlgebra.TypeATwo

end
