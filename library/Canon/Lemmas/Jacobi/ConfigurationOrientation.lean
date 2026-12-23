/-
The order of the frame vectors in a configuration density.
-/
import Canon.Jacobi.ConfigurationIntegral
import Mathlib.GroupTheory.Perm.Sign

/-!
# The orientation of configuration spaces by a graph

* `Jacobi.Diagram.edgeWedge_comp_perm`: the wedge product over the edges is a form of top degree,
  so another order of the frame vectors changes it by the sign of the change only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Listing the frame vectors in another order multiplies the wedge over the edges by the sign of
the permutation: the orientation by half-edges and the product orientation differ by a sign
only. -/
theorem edgeWedge_comp_perm (D : Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3))
    (π : Equiv.Perm (Fin m × Fin 3)) :
    D.edgeWedge η x (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * D.edgeWedge η x w := by
  simp only [edgeWedge, Function.comp_apply]
  rw [mul_left_comm ((Equiv.Perm.sign π : ℤ) : ℝ),
    Finset.mul_sum _ _ ((Equiv.Perm.sign π : ℤ) : ℝ)]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply, map_mul, Units.val_mul,
    Int.cast_mul]
  rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

end Jacobi.Diagram

end
