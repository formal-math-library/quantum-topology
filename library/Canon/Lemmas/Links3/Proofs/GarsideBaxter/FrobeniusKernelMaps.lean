import Canon.Lemmas.Links3.AlgebraicGroup.GLFrobeniusKernel
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.FrobeniusKernel

/-!
# The structure of the Frobenius kernels of the general linear group

The isomorphism between the two coordinate algebras of a Frobenius kernel takes the coordinate
functions, the maps given by a matrix and the maps of the Hopf algebra to each other.

## Main results

* `Published3.Links.FrobeniusKernel.coordinateEquiv_entry_sub_one`: the coordinate functions.
* `Published3.Links.FrobeniusKernel.lift_coordinateEquiv`: the maps given by a matrix.
* `Published3.Links.FrobeniusKernel.comulAlg_coordinateEquiv`, `counitAlg_coordinateEquiv`,
  `antipodeAlg_coordinateEquiv`: the maps of the Hopf algebra.
-/

open scoped TensorProduct

namespace Published3.Links.FrobeniusKernel

open GarsideBaxter.FiniteGeneration.GeneralLinear

variable {k : Type*} [Field k] {n : Type} [DecidableEq n] {p r : ℕ} [CharP k p] [Fact p.Prime]
  [Fintype n]

/-- The coordinate functions are the entries of `g - 1` for the generic matrix `g`. -/
theorem coordinateEquiv_entry_sub_one (i j : n) :
    coordinateEquiv k n p r ((GLFrobeniusKernel.entry k n p r - 1) i j) =
      Coordinate.coord k p r (i, j) := by
  rw [Matrix.sub_apply, map_sub, coordinateEquiv_entry, Coordinate.entry_apply, sub_eq_iff_eq_add']
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- The maps given by a matrix agree. -/
theorem lift_coordinateEquiv {T : Type*} [CommRing T] [Algebra k T] (M : Matrix n n T)
    (hM : M.map (· ^ p ^ r) = 1) (x : GLFrobeniusKernel k n p r) :
    Coordinate.lift M hM (coordinateEquiv k n p r x) = GLFrobeniusKernel.lift M hM x :=
  DFunLike.congr_fun (f := (Coordinate.lift M hM).comp (toCoordinate k n p r))
    (GLFrobeniusKernel.algHom_ext fun i j =>
      (congrArg (Coordinate.lift M hM) (toCoordinate_entry k n p r i j)).trans
        ((Coordinate.lift_entry M hM i j).trans (GLFrobeniusKernel.lift_entry M hM i j).symm)) x

/-- The comultiplications agree. -/
theorem comulAlg_coordinateEquiv (x : GLFrobeniusKernel k n p r) :
    Coordinate.comulAlg k n p r (coordinateEquiv k n p r x) =
      TensorProduct.map (coordinateEquiv k n p r : _ →ₗ[k] _) (coordinateEquiv k n p r : _ →ₗ[k] _)
        (Coalgebra.comul x) :=
  (CoalgHomClass.map_comp_comul_apply (coordinateEquiv k n p r) x).symm

/-- The counits agree. -/
theorem counitAlg_coordinateEquiv (x : GLFrobeniusKernel k n p r) :
    Coordinate.counitAlg k n p r (coordinateEquiv k n p r x) = Coalgebra.counit x :=
  CoalgHomClass.counit_comp_apply (coordinateEquiv k n p r) x

/-- The inverses of the generic matrices agree. -/
theorem map_inv_entry : (GLFrobeniusKernel.entry k n p r)⁻¹.map (toCoordinate k n p r) =
    Coordinate.inverseEntry k n p r := by
  refine (left_inv_eq_right_inv Coordinate.inverseEntry_mul ?_).symm
  rw [← show (GLFrobeniusKernel.entry k n p r).map (toCoordinate k n p r) = _ from
      Matrix.ext (toCoordinate_entry k n p r), ← Matrix.map_mul,
    Matrix.mul_nonsing_inv _ GLFrobeniusKernel.isUnit_det_entry, Matrix.map_one _ (map_zero _)
      (map_one _)]

/-- The antipodes agree. -/
theorem antipodeAlg_coordinateEquiv (x : GLFrobeniusKernel k n p r) :
    Coordinate.antipodeAlg k n p r (coordinateEquiv k n p r x) =
      coordinateEquiv k n p r (HopfAlgebra.antipode k x) := by
  refine DFunLike.congr_fun (f := (Coordinate.antipodeAlg k n p r).comp (toCoordinate k n p r))
    (g := (toCoordinate k n p r).comp (HopfAlgebra.antipodeAlgHom k _))
    (GLFrobeniusKernel.algHom_ext fun i j => ?_) x
  refine (congrArg (Coordinate.antipodeAlg k n p r) (toCoordinate_entry k n p r i j)).trans
    ((Coordinate.antipodeAlg_entry i j).trans ?_)
  rw [← map_inv_entry]
  exact congrArg (toCoordinate k n p r) (GLFrobeniusKernel.antipode_entry i j).symm

end Published3.Links.FrobeniusKernel
