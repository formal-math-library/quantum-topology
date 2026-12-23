/-
The inverse transpose of the special linear groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist

/-!
# The inverse transpose of `SL_n`

The map `g ↦ (g⁻¹)ᵀ` is an involutive automorphism of `SL_n`; on the entries it is the antipode
followed by the transpose, and on the Lie algebra `ξ ↦ -ξᵀ`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.GroupInvolution.inverseTranspose n`: the involution.

## Main results

* `GarsideBaxter.MooreTachikawa.GroupInvolution.tangentMatrix_inverseTranspose`: its differential.
-/

noncomputable section

open TensorProduct Matrix HopfAlgebra HopfAlgebra.SpecialLinearFunctions

namespace GarsideBaxter.MooreTachikawa.GroupInvolution

variable (n : ℕ)

/-- The inverse transpose on functions. -/
def inverseTransposeAlg : SpecialLinearFunctions ℂ n →ₐ[ℂ] SpecialLinearFunctions ℂ n :=
  lift (adjugate (generic ℂ n))ᵀ (by rw [det_transpose, det_adjugate, det_generic, one_pow])

/-- The image of an entry is the antipode of the transposed entry. -/
theorem inverseTransposeAlg_entry (i j : Fin n) :
    inverseTransposeAlg n (entry ℂ n i j) = adjugate (generic ℂ n) j i :=
  lift_entry _ _ i j

/-- The inverse transpose as an endomorphism of the bialgebra of functions. -/
def inverseTransposeHom : SpecialLinearFunctions ℂ n →ₐc[ℂ] SpecialLinearFunctions ℂ n :=
  BialgHom.ofAlgHom (inverseTransposeAlg n)
    (algHom_ext fun i j ↦ by
      show counitAlg ℂ n (inverseTransposeAlg n _) = counitAlg ℂ n _
      rw [inverseTransposeAlg_entry, counitAlg_entry]
      have := congrFun (congrFun ((counitAlg ℂ n).map_adjugate (generic ℂ n)) j) i
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply] at this
      rw [this, show (counitAlg ℂ n).mapMatrix (generic ℂ n) = 1 from
        Matrix.ext fun a b ↦ counitAlg_entry ℂ n a b, adjugate_one, Matrix.one_apply,
        Matrix.one_apply]
      exact if_congr eq_comm rfl rfl)
    (algHom_ext fun i j ↦ by
      show Algebra.TensorProduct.map (inverseTransposeAlg n) (inverseTransposeAlg n)
        (comulAlg ℂ n (entry ℂ n i j)) = comulAlg ℂ n (inverseTransposeAlg n _)
      rw [comulAlg_entry, map_sum, inverseTransposeAlg_entry]
      have h := congrFun (congrFun ((comulAlg ℂ n).map_adjugate (generic ℂ n)) j) i
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply] at h
      rw [h, show (comulAlg ℂ n).mapMatrix (generic ℂ n) =
        (Algebra.TensorProduct.includeLeft : SpecialLinearFunctions ℂ n →ₐ[ℂ] _).mapMatrix
          (generic ℂ n) * (Algebra.TensorProduct.includeRight :
            SpecialLinearFunctions ℂ n →ₐ[ℂ] _).mapMatrix (generic ℂ n) from
          Matrix.ext fun a b ↦ by simp [generic, comulAlg_entry, Matrix.mul_apply],
        adjugate_mul_distrib, ← AlgHom.map_adjugate, ← AlgHom.map_adjugate, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [inverseTransposeAlg_entry, Algebra.TensorProduct.tmul_mul_tmul])

/-- The inverse transpose is an involution. -/
theorem inverseTransposeHom_apply_apply (f : SpecialLinearFunctions ℂ n) :
    inverseTransposeHom n (inverseTransposeHom n f) = f := by
  refine DFunLike.congr_fun (algHom_ext
    (f := (inverseTransposeAlg n).comp (inverseTransposeAlg n))
    (g := AlgHom.id ℂ _) fun i j ↦ ?_) f
  show inverseTransposeAlg n (inverseTransposeAlg n _) = entry ℂ n i j
  rw [inverseTransposeAlg_entry]
  have h := congrFun (congrFun ((inverseTransposeAlg n).map_adjugate (generic ℂ n)) j) i
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply] at h
  rw [h, show (inverseTransposeAlg n).mapMatrix (generic ℂ n) = (adjugate (generic ℂ n))ᵀ from
    Matrix.ext fun a b ↦ inverseTransposeAlg_entry n a b, ← adjugate_transpose]
  refine Eq.trans (Matrix.transpose_apply _ j i) ?_
  suffices hA : adjugate (adjugate (generic ℂ n)) = generic ℂ n from congrFun (congrFun hA i) j
  have h1 := adjugate_mul (generic ℂ n)
  have h2 := adjugate_mul (adjugate (generic ℂ n))
  rw [det_generic, one_smul] at h1
  rw [det_adjugate, det_generic, one_pow, one_smul] at h2
  calc _ = adjugate (adjugate (generic ℂ n)) * (adjugate (generic ℂ n) * (generic ℂ n)) := by
        rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The inverse transpose of `SL_n`. -/
def inverseTranspose : GroupInvolution (ComplexAlgebraicGroup.specialLinear n) :=
  ⟨inverseTransposeHom n, inverseTransposeHom_apply_apply n⟩

variable {n}

/-- The differential of the inverse transpose is `ξ ↦ -ξᵀ`. -/
theorem tangentMatrix_inverseTranspose
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n)) :
    tangentMatrix ((inverseTranspose n).lie ξ) = -(tangentMatrix ξ)ᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  show PointDerivation.toForm ℂ (SpecialLinearFunctions ℂ n) ξ
      (inverseTransposeAlg n (entry ℂ n i j)) =
    -PointDerivation.toForm ℂ (SpecialLinearFunctions ℂ n) ξ (entry ℂ n j i)
  rw [← PointDerivation.toForm_antipode, inverseTransposeAlg_entry]
  exact congrArg (PointDerivation.toForm ℂ _ ξ) (antipodeAlg_entry ℂ n j i).symm

/-- On the dual of the Lie algebra the inverse transpose is `M ↦ -Mᵀ`. -/
theorem traceDual_inverseTranspose (M : Matrix (Fin n) (Fin n) ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n)) :
    ComplexAlgebraicGroup.traceDual M ((inverseTranspose n).lie ξ) =
      ComplexAlgebraicGroup.traceDual (-Mᵀ) ξ := by
  show (M * tangentMatrix ((inverseTranspose n).lie ξ)).trace =
    (-Mᵀ * tangentMatrix ξ).trace
  rw [tangentMatrix_inverseTranspose, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
    Matrix.trace_neg, ← Matrix.trace_transpose (M * _), Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

end GarsideBaxter.MooreTachikawa.GroupInvolution

namespace GarsideBaxter.MooreTachikawa

/-- The matrix of the inverse transpose of a point. -/
theorem pointMatrix_inverseTranspose {n : ℕ} (g : (ComplexAlgebraicGroup.specialLinear n).Point) :
    (pointMatrix ((GroupInvolution.inverseTranspose n).point g)).1 =
      (pointMatrix g).1.adjugateᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  show g (GroupInvolution.inverseTransposeAlg n (entry ℂ n i j)) = _
  rw [GroupInvolution.inverseTransposeAlg_entry]
  exact congrFun (congrFun (AlgHom.map_adjugate g (generic ℂ n)) j) i

end GarsideBaxter.MooreTachikawa
