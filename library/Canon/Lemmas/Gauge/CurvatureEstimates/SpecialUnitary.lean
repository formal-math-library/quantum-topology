/-
The Lie algebra of `SU(2)` as Euclidean three-space, for the estimates on the curvature.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic
import Canon.Lemmas.Gauge.CylinderDecay.Fibre
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.SU2Rep.QuaternionConj
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Lie algebra of `SU(2)` as an inner product space

The estimates on the curvature take values in a real inner product space with an invariant
bracket, gauge transformations and energies in complex matrices.  Twice the cross product of
Euclidean three-space corresponds to the commutator under the isometry `su2Matrix` of that space
with the Lie algebra of `SU(2)` for the operator norm.

## Main definitions

* `Gauge.CurvatureEstimates.su2Bracket`: twice the cross product.
* `Gauge.CurvatureEstimates.su2Matrix`: the isometry onto the Lie algebra of `SU(2)`.
* `Gauge.CurvatureEstimates.su2Coord`: its left inverse on all matrices.

## Main results

* `Gauge.CurvatureEstimates.su2Matrix_curv`, `Gauge.CurvatureEstimates.su2Matrix_covD`: curvature
  and covariant derivative of a form in matrices.
* `Gauge.CurvatureEstimates.sum_norm_sq_su2Matrix`: the Frobenius norm.
-/

open scoped Matrix.Norms.L2Operator RealInnerProductSpace ContDiff
open Matrix SU2Rep Gauge.CylinderDecay

noncomputable section

namespace Gauge.CurvatureEstimates

/-- Twice the cross product, an invariant bracket on Euclidean three-space: the commutator of
`su(2)` in the coordinates of `su2Mat`. -/
def su2Bracket : InvariantBracket (Space 3) where
  toCLM := (2 : ℝ) • br
  skew u v := by simp [br_swap u v]
  invariant u v w := by
    simp [real_inner_smul_left, real_inner_smul_right, inner_br_left]
  leibniz u v w := by simp [smul_smul, br_br u v w, smul_add]

/-- The bracket is twice the cross product. -/
theorem su2Bracket_apply (u v : Space 3) : su2Bracket.toCLM u v = (2 : ℝ) • br u v :=
  rfl

/-- A matrix of `su(2)` as a linear map of its coordinates. -/
def su2MatrixLinear : Space 3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := su2Mat (v 0) (v 1) (v 2)
  map_add' u v := (su2Mat_add _ _ _ _ _ _).symm
  map_smul' c v := (smul_su2Mat c _ _ _).symm

/-- The matrix of a vector of coordinates has the norm of the vector. -/
theorem norm_su2MatrixLinear (v : Space 3) : ‖su2MatrixLinear v‖ = ‖v‖ := by
  show ‖su2Mat (v 0) (v 1) (v 2)‖ = ‖v‖
  set X := su2Mat (v 0) (v 1) (v 2) with hX
  have hskew : star X = -X := (mem_su2_iff.1 (su2Mat_mem _ _ _)).1
  have h : ‖X‖ * ‖X‖ = ‖v‖ * ‖v‖ := by
    rw [← CStarRing.norm_star_mul_self, hskew, neg_mul, norm_neg, hX, su2Mat_mul_self, norm_smul,
      norm_one, mul_one, ← pow_two ‖v‖, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      norm_neg, Real.norm_of_nonneg
        (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _))]
    ring
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h

/-- The isometry of Euclidean three-space with the Lie algebra of `SU(2)`. -/
def su2Matrix : Space 3 →ₗᵢ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ⟨su2MatrixLinear, norm_su2MatrixLinear⟩

/-- The matrix of a vector of coordinates. -/
theorem su2Matrix_apply (v : Space 3) : su2Matrix v = su2Mat (v 0) (v 1) (v 2) :=
  rfl

/-- The coordinates of the part in `su(2)` of a matrix. -/
def su2Coord : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => WithLp.toLp 2 fun c => su2CoordLin c X
      map_add' := fun X Y => by ext c; simp
      map_smul' := fun r X => by ext c; simp }

/-- The coordinates of a matrix, one by one. -/
theorem su2Coord_apply (X : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 3) :
    su2Coord X c = su2CoordLin c X :=
  rfl

/-- The coordinates of the matrix of a vector are the vector. -/
@[simp] theorem su2Coord_su2Matrix (v : Space 3) : su2Coord (su2Matrix v) = v := by
  ext c
  rw [su2Coord_apply, su2Matrix_apply]
  exact su2CoordLin_su2Mat (WithLp.ofLp v) c

/-- A matrix of the Lie algebra is the matrix of its coordinates. -/
theorem su2Matrix_su2Coord {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) : su2Matrix (su2Coord X) = X := by
  rw [lieAlgebra_specialUnitaryGroup_two] at hX
  exact su2Mat_su2CoordLin hX

/-- The matrix of a vector of coordinates lies in the Lie algebra. -/
theorem su2Matrix_mem_lieAlgebra (v : Space 3) :
    su2Matrix v ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) :=
  su2Mat_mem_lieAlgebra _ _ _

/-- The matrix of a vector of coordinates is skew-adjoint. -/
theorem star_su2Matrix (v : Space 3) : star (su2Matrix v) = -su2Matrix v :=
  (mem_su2_iff.1 (su2Mat_mem _ _ _)).1

/-- The bracket goes to the commutator. -/
theorem su2Matrix_bracket (u v : Space 3) :
    su2Matrix (su2Bracket.toCLM u v) = su2Matrix u * su2Matrix v - su2Matrix v * su2Matrix u := by
  simp only [su2Matrix_apply, su2Mat_commutator, su2Bracket_apply, PiLp.smul_apply,
    br_apply_apply, smul_eq_mul]
  congr 1

/-- The sum of the squares of the absolute values of the entries is twice the square of the
norm. -/
theorem sum_norm_sq_su2Matrix (v : Space 3) :
    ∑ p, ∑ q, ‖su2Matrix v p q‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [su2Matrix_apply, su2Mat, Fin.sum_univ_two, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- The trace of a product is minus twice the inner product. -/
theorem re_trace_su2Matrix_mul (u v : Space 3) :
    (Matrix.trace (su2Matrix u * su2Matrix v)).re = -2 * ⟪u, v⟫ := by
  rw [su2Matrix_apply, su2Matrix_apply, re_trace_su2Mat_mul]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

variable {n : ℕ} {U : Set (Space n)}

/-- The coordinates of a smooth form are smooth. -/
theorem contDiffOn_su2Coord {A : Space n → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fun y => su2Coord (A y)) U :=
  su2Coord.contDiff.comp_contDiffOn hA

/-- The partial derivative of a function with values in the Lie algebra. -/
theorem su2Matrix_pd {f : Space n → Space 3} {x : Space n} (hf : DifferentiableAt ℝ f x)
    (i : Fin n) : su2Matrix (pd i f x) = pd i (fun y => su2Matrix (f y)) x := by
  have h := su2Matrix.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  rw [pd, pd, show (fun y => su2Matrix (f y)) = su2Matrix.toContinuousLinearMap ∘ f from rfl,
    h.fderiv]
  rfl

/-- The covariant derivative in matrices. -/
theorem su2Matrix_covD (a : Fin n → Space n → Space 3) {f : Space n → Space 3} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    su2Matrix (covD su2Bracket a i f x) = pd i (fun y => su2Matrix (f y)) x +
      (su2Matrix (a i x) * su2Matrix (f x) - su2Matrix (f x) * su2Matrix (a i x)) := by
  rw [covD, map_add, su2Matrix_pd hf, su2Matrix_bracket]

/-- The curvature in matrices. -/
theorem su2Matrix_curv {a : Fin n → Space n → Space 3} {x : Space n}
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (i j : Fin n) :
    su2Matrix (curv su2Bracket a i j x) =
      pd i (fun y => su2Matrix (a j y)) x - pd j (fun y => su2Matrix (a i y)) x +
        (su2Matrix (a i x) * su2Matrix (a j x) - su2Matrix (a j x) * su2Matrix (a i x)) := by
  rw [curv, map_add, map_sub, su2Matrix_pd (ha j), su2Matrix_pd (ha i), su2Matrix_bracket]

end Gauge.CurvatureEstimates

end
