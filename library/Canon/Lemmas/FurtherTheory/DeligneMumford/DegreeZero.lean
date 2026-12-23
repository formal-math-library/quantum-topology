/-
The underlying topological field theory of a theory on the Deligne–Mumford spaces.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.UnitalCohFT
import Canon.Lemmas.FurtherTheory.UnitalCohFT.DegreeZero

/-!
# The degree-zero part is determined by the product

For theories on the Deligne–Mumford spaces the values of the classes at points, and with them the
classes of degree zero, are determined by the pairing and the quantum product.

## Main results

* `FurtherTheory.FlatCohFT.valueAt_omega_eq`, `degreeZero_omega_eq`.
-/

open AlgebraicTopology

noncomputable section

namespace FurtherTheory.FlatCohFT

open StableNodalCurve (Moduli)
open DeligneMumford

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {one : V} {F F' : FlatCohFT η one}

/-- **Theories with the same product have the same values at points.** -/
theorem valueAt_omega_eq (h : ∀ u w, F.mul u w = F'.mul u w) {g n : ℕ} (v : Fin n → V)
    (p : Moduli g n) : ComplexCohomology.valueAt p (F.omega g n v) =
      ComplexCohomology.valueAt p (F'.omega g n v) :=
  CohFT.valueAt_omega_eq (F := F'.toUnital) (F' := F.toUnital) isDeligneMumford_data rfl
    (fun u w => (toUnital_mul F u w).trans ((h u w).trans (toUnital_mul F' u w).symm)) v p

/-- **The underlying topological field theory is determined by the product.** -/
theorem degreeZero_omega_eq (h : ∀ u w, F.mul u w = F'.mul u w) (g n : ℕ) (v : Fin n → V) :
    F.degreeZero.omega g n v = F'.degreeZero.omega g n v :=
  CohFT.degreeZero_omega_eq (F := F'.toUnital) (F' := F.toUnital) isDeligneMumford_data rfl
    (fun u w => (toUnital_mul F u w).trans ((h u w).trans (toUnital_mul F' u w).symm)) g n v

end FurtherTheory.FlatCohFT

end
