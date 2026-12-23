import Canon.Lemmas.LieSuper.BasisChange
import Canon.Lemmas.LieSuper.RotationTripod

/-!
# Pairing the tensor of a Jacobi diagram with a multilinear form

The tensor of a numbered Jacobi diagram for a Lie superalgebra is given by its coefficients in a
homogeneous basis.  Its pairing with a multilinear form does not depend on the basis.  For the
rotation algebra and the tripod the pairing is computed.
-/

namespace Published2.LieSuper

open Jacobi LieSuperalgebraB LieSuperalgebraB.Witness Matrix

/-- The pairing of the tensor of a diagram with a multilinear form, computed in two homogeneous
bases, has the same value. -/
theorem sum_tensorCoeff_mul_apply {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
    {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L} (b : g.HomogeneousBasis ι)
    (b' : g.HomogeneousBasis ι') {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (F : MultilinearMap R (fun _ : Fin m => L) R) :
    ∑ a' : Fin m → ι', g.tensorCoeff B b' D a' * F (fun l => b'.basis (a' l)) =
      ∑ a : Fin m → ι, g.tensorCoeff B b D a * F (fun l => b.basis (a l)) := by
  have h1 : ∀ a' : Fin m → ι', F (fun l => b'.basis (a' l)) =
      ∑ a : Fin m → ι, (∏ l, b.basis.repr (b'.basis (a' l)) (a l)) * F fun l => b.basis (a l) := by
    intro a'
    conv_lhs => rw [show (fun l => b'.basis (a' l)) = fun l =>
      ∑ j, b.basis.repr (b'.basis (a' l)) j • b.basis j from funext fun l => (b.basis.sum_repr _).symm]
    rw [F.map_sum]
    exact Finset.sum_congr rfl fun a _ => F.map_smul_univ _ _
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_tensorCoeff_mul_prod_repr b b' D a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a' _ => (mul_assoc _ _ _).symm

/-- The pairing of the tensor of the tripod for the rotation algebra with the product of the dot
products with three vectors, in any homogeneous basis: minus the triple product. -/
theorem sum_tensorCoeff_rotation_tripod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : rotation.HomogeneousBasis ι) (x y z : Fin 3 → ℚ) :
    ∑ a : Fin 3 → ι, rotation.tensorCoeff dotForm b Diagram.tripod a *
      ((MultilinearMap.mkPiAlgebraFin ℚ 3 ℚ).compLinearMap fun i => dotForm (![x, y, z] i))
        (fun l => b.basis (a l)) = -(crossProduct x y ⬝ᵥ z) := by
  rw [sum_tensorCoeff_mul_apply rotationBasis b]
  have h1 : ∀ a : Fin 3 → Fin 3, ((MultilinearMap.mkPiAlgebraFin ℚ 3 ℚ).compLinearMap fun i =>
      dotForm (![x, y, z] i)) (fun i => rotationBasis.basis (a i)) =
        x (a 0) * (y (a 1) * z (a 2)) := fun a => by
    simp [List.ofFn_succ, rotationBasis_basis, dotForm_apply]
  simp only [h1, tensorCoeff_rotation_tripod]
  rw [sum_fin_three_arrow_add fun i j k => -(crossProduct (Pi.single i (1 : ℚ))
    (Pi.single j 1) ⬝ᵥ Pi.single k 1) * (x i * (y j * z k))]
  simp [Fin.sum_univ_three, cross_apply, dotProduct]
  ring

end Published2.LieSuper
