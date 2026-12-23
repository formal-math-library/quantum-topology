import Canon.Lemmas.HigherFusion.FusionTwo.SpinConjugation
import Canon.Lemmas.StringGroup.PathComponents
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The rotations of the spin group of Euclidean space, as matrices

The matrix of the rotation `v ↦ x v x⁻¹` of an element `x` of `Spin(n)` in the standard basis is
orthogonal, depends multiplicatively and continuously on `x`, and is the identity for `x = -1`.
-/

open InnerProductSpace CliffordAlgebra

namespace HigherFusion

variable {n : ℕ}

/-- The matrices multiply as the elements of the spin group. -/
theorem spinMatrix_mul (x y : spin (EuclideanSpace ℝ (Fin n))) :
    (Matrix.of fun i j => spinAd (x * y) (EuclideanSpace.single j (1 : ℝ)) i
        : Matrix (Fin n) (Fin n) ℝ) =
      (Matrix.of fun i j => spinAd x (EuclideanSpace.single j (1 : ℝ)) i
          : Matrix (Fin n) (Fin n) ℝ) *
        (Matrix.of fun i j => spinAd y (EuclideanSpace.single j (1 : ℝ)) i
            : Matrix (Fin n) (Fin n) ℝ) := by
  have h : ∀ z : spin (EuclideanSpace ℝ (Fin n)), (Matrix.of fun i j => spinAd z
      (EuclideanSpace.single j (1 : ℝ)) i : Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (spinAd z) := fun z => by
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [h, h, h, show spinAd (x * y) = spinAd x ∘ₗ spinAd y from
    LinearMap.ext (spinAd_mul_apply x y)]
  exact LinearMap.toMatrix_comp _ _ _ _ _

/-- The matrices are orthogonal. -/
theorem spinMatrix_mem_orthogonalGroup (x : spin (EuclideanSpace ℝ (Fin n))) :
    (Matrix.of fun i j => spinAd x (EuclideanSpace.single j (1 : ℝ)) i : Matrix (Fin n) (Fin n) ℝ) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  let L := LinearIsometry.mk (spinAd x) (norm_spinAd_apply x)
  have h : inner ℝ (spinAd x (EuclideanSpace.single i 1)) (spinAd x (EuclideanSpace.single j 1)) =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
    L.inner_map_map _ _
  simpa [Matrix.mul_apply, PiLp.inner_apply, Matrix.one_apply, mul_comm,
    eq_comm] using h

/-- The matrix of `-1` is the identity. -/
theorem spinMatrix_of_val_eq_neg_one (x : spin (EuclideanSpace ℝ (Fin n)))
    (hx : ((x : (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin n))))ˣ) :
      CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin n)))) = -1) :
    (Matrix.of fun i j => spinAd x (EuclideanSpace.single j (1 : ℝ)) i
        : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  have h := spinAd_apply_of_commute x (EuclideanSpace.single j (1 : ℝ))
    (by rw [hx]; exact Commute.neg_one_left _)
  simp [h, Matrix.one_apply]

/-- The matrix of `1` is the identity. -/
theorem spinMatrix_one :
    (Matrix.of fun i j => spinAd (1 : spin (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single j (1 : ℝ)) i : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  have h := spinAd_apply_of_commute (1 : spin (EuclideanSpace ℝ (Fin n)))
    (EuclideanSpace.single j (1 : ℝ)) (Commute.one_left _)
  simp [h, Matrix.one_apply]

/-- The matrix depends continuously on the element of the spin group. -/
theorem continuous_spinMatrix :
    Continuous fun x : spin (EuclideanSpace ℝ (Fin n)) =>
      (Matrix.of fun i j => spinAd x (EuclideanSpace.single j (1 : ℝ)) i
          : Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  let V := EuclideanSpace ℝ (Fin n)
  have h1 : Continuous fun x : spin V =>
      ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) :=
    Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous fun x : spin V =>
      (((x : (CliffordAlgebra (negNormSq V))ˣ)⁻¹ : (CliffordAlgebra (negNormSq V))ˣ) :
        CliffordAlgebra (negNormSq V)) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have : Module.Finite ℝ (CliffordAlgebra (negNormSq V)) := finite_cliffordAlgebra V
  have : IsModuleTopology ℝ (CliffordAlgebra (negNormSq V)) := ⟨rfl⟩
  have : IsTopologicalRing (CliffordAlgebra (negNormSq V)) :=
    IsModuleTopology.isTopologicalRing ℝ _
  have h3 : Continuous (ExteriorAlgebra.ιInv ∘ₗ (equivExterior (negNormSq V)).toLinearMap :
      CliffordAlgebra (negNormSq V) →ₗ[ℝ] V) :=
    IsModuleTopology.continuous_of_linearMap _
  have h4 : Continuous fun x : spin V => spinAd x (EuclideanSpace.single j 1) :=
    h3.comp (h1.mul (continuous_const.mul h2))
  exact (PiLp.continuous_apply 2 _ i).comp h4

end HigherFusion
