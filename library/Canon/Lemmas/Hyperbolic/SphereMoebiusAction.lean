/-
The action of PSL(2, C) on the Riemann sphere.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.SphereAction
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The Möbius action of `PSL(2, ℂ)` on the sphere

## Main definitions

* `Hyperbolic.sphereMoebius`: `PSL(2, ℂ)` permuting the Riemann sphere.
* `Hyperbolic.sphereMoebiusAction`: the same as an action.
-/

open Matrix
open scoped MatrixGroups OnePoint

namespace Hyperbolic

/-- A central matrix of `SL(2, ℂ)` fixes every point of the Riemann sphere. -/
theorem toGL_smul_eq_self_of_mem_center {g : SL(2, ℂ)} (hg : g ∈ Subgroup.center SL(2, ℂ))
    (x : OnePoint ℂ) : Matrix.SpecialLinearGroup.toGL g • x = x := by
  obtain ⟨r, hr, hrg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have he : ∀ i j, (Matrix.SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) i j =
      Matrix.scalar (Fin 2) r i j := fun i j => (congrFun (congrFun hrg i) j).symm
  induction x using OnePoint.rec with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [he]
  | coe z => rw [OnePoint.smul_some_eq_ite]; simp [he, hr0]

/-- The homomorphism by which `PSL(2, ℂ)` permutes the Riemann sphere. -/
noncomputable def sphereMoebius :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* Equiv.Perm (OnePoint ℂ) :=
  QuotientGroup.lift _
    ((MulAction.toPermHom (GL (Fin 2) ℂ) (OnePoint ℂ)).comp Matrix.SpecialLinearGroup.toGL)
    fun _ hg => Equiv.ext fun x => toGL_smul_eq_self_of_mem_center hg x

/-- The class of a matrix permutes the sphere as that matrix does. -/
theorem sphereMoebius_mk (g : SL(2, ℂ)) (x : OnePoint ℂ) :
    sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) x = moebiusAtInfinity g x :=
  rfl

/-- The action of `PSL(2, ℂ)` on the Riemann sphere by Möbius transformations. -/
@[reducible]
noncomputable def sphereMoebiusAction :
    MulAction (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (OnePoint ℂ) :=
  MulAction.compHom _ sphereMoebius

end Hyperbolic
